#!/usr/bin/perl
# merge_stats.pl -- merge the machine-readable lines of several main_check / sampler outputs.
# usage: perl merge_stats.pl [--worst] file1 file2 ...
use strict; use warnings;
my $showWorst = 0; if (@ARGV && $ARGV[0] eq '--worst') { $showWorst = 1; shift @ARGV; }
my (%n, %viol, %undec, %worst, %worstFile, %fam, %famdp, %chk, %chkf, @run, %nodes, %width, $bad);
@run = (0, 0, 0, 0, 0); $bad = 0; my $files = 0; my ($sInst, $sRuns, $sCombos) = (0, 0, 0);
for my $f (@ARGV) {
  open(my $fh, '<', $f) or die "cannot open $f"; $files++; my $done = 0;
  while (my $l = <$fh>) { chomp $l; $l =~ s/\r$//;
    if ($l =~ /^STAT\t/) { my (undef, $k, $a, $b, $c, $w) = split /\t/, $l; $n{$k} += $a; $viol{$k} += $b; $undec{$k} += $c;
      if (!defined $worst{$k} || $w > $worst{$k}) { $worst{$k} = $w; $worstFile{$k} = $f; } }
    elsif ($l =~ /^FAM\t/) { my (undef, $k, $a, $b) = split /\t/, $l; $fam{$k} += $a; $famdp{$k} += ($b // 0); }
    elsif ($l =~ /^RUN\t/) { my (undef, @v) = split /\t/, $l; $run[$_] += $v[$_] for 0 .. 4; $done = 1; }
    elsif ($l =~ /^CHK\t/) { my (undef, $k, $a, $b) = split /\t/, $l; $chk{$k} += $a; $chkf{$k} += $b; $done = 1; }
    elsif ($l =~ /^NODES\t/) { for my $p (split /\t/, $l) { next unless $p =~ /^(\d+):(\d+)$/; $nodes{$1} += $2; } }
    elsif ($l =~ /^WIDTH\t/) { for my $p (split /\t/, $l) { next unless $p =~ /^(\d+):(\d+)$/; $width{$1} += $2; } }
    elsif ($l =~ /^SEED \d+: instances=(\d+) \(nodes.*runs=(\d+), .*combinations=(\d+)/) { $sInst += $1; $sRuns += $2; $sCombos += $3; }
    elsif ($l =~ /^(VIOLATION|FAILURE|BRUTE MISMATCH|DP SELF-CHECK FAILED|INTERNAL)/) { $bad++; }
  }
  close $fh; print "WARNING: $f has no final summary (run incomplete?)\n" unless $done;
}
print "files merged: $files; lines flagged VIOLATION/FAILURE/MISMATCH: $bad\n\n";
if (%n) {
  print "instances=$run[0], instances with DP=$run[1], (instance,weights) analysed=$run[2], of which with A3=$run[3], brute-force coin enumerations=$run[4]\n\n";
  print "| family | instances | with DP |\n|---|---|---|\n"; print "| $_ | $fam{$_} | $famdp{$_} |\n" for sort keys %fam;
  print "\n| check | #tests | violations | undecided | worst ratio |\n|---|---|---|---|---|\n";
  for my $k (sort keys %n) { my $w = $worst{$k} < 0 ? 'n/a' : sprintf('%.6f', $worst{$k}); print "| $k | $n{$k} | $viol{$k} | $undec{$k} | $w |\n"; }
}
if (%chk) {
  print "sampler: instances=$sInst, (instance,weights) runs=$sRuns, (run,M,W) combinations=$sCombos\n\n";
  print "| family | instances |\n|---|---|\n"; print "| $_ | $fam{$_} |\n" for sort keys %fam;
  print "\nnodes histogram: " . join(' ', map { "$_:$nodes{$_}" } sort { $a <=> $b } keys %nodes) . "\nwidth histogram: " . join(' ', map { "ω=$_:$width{$_}" } sort { $a <=> $b } keys %width) . "\n";
  print "\n| check | #tests | failures |\n|---|---|---|\n"; print "| $_ | $chk{$_} | $chkf{$_} |\n" for sort keys %chk;
}
if ($showWorst) {
  print "\n## Worst cases in full\n";
  for my $k (sort keys %worst) { next if $worst{$k} < 0; next if $k =~ /^..\[/;
    open(my $fh, '<', $worstFile{$k}) or next; my $on = 0; my $q = quotemeta("WORST $k :");
    while (my $l = <$fh>) { $l =~ s/\r?\n$//; if ($l =~ /^$q/) { $on = 1; print "\n```\n$l   [from $worstFile{$k}]\n"; next; } if ($on) { if ($l eq '') { print "```\n"; last; } print "$l\n"; } }
    close $fh; }
}
