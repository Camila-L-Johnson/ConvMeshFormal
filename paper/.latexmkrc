# paper/.latexmkrc
# Deterministic, shell-escape-disabled LaTeX build configuration for ConvMeshSpec.

$ENV{'SOURCE_DATE_EPOCH'} = '1704067200' unless defined $ENV{'SOURCE_DATE_EPOCH'};
$ENV{'FORCE_SOURCE_DATE'} = '1';

$pdf_mode        = 1;
$postscript_mode = 0;
$dvi_mode        = 0;
$bibtex_use      = 2;
$pdflatex        = 'pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error %O %S';
