# A certified decimal correction for Kimberling’s continued-fraction transform

Olivier Roland and Codex (OpenAI), 30 November 2026.

The paper proves that all seventh and later iterates beginning in (2,3) have the digit 9 at index 69, where OEIS A229597 prints 8. For rational inputs the final regular convergent repeats indefinitely, following the registered conjecture. If the orbit of e converges under this convention, its limit has the stated digit. The existence and universality of the limit remain open.

## Replaying the certificate

Keep the files together. With Python 3.10 or later, run the following commands.

```sh
python3 verify.py
python3 verify_quadratic.py
```

The first program uses outward-rounded rational interval iterations. The separately written second program compares the endpoints by exact signs at quadratic roots. Both programs use only the Python standard library, read the same nine frozen intervals from `certificate.json`, and compare the result with the digit and offset lines from the OEIS entry in `oeis-digits.txt`. Each checks the starting interval, all cylinder containments, the nine image inclusions, the final invariant interval and the position of the first differing digit. The JSON provenance hash records the full source entry, including its prose. The bundled extract contains only the digits and offset.

The PDF and its standalone LaTeX source are `decimal-window.pdf` and `decimal-window.tex`. Two ordinary runs of `pdflatex decimal-window.tex` resolve cross-references.

[Clark Kimberling’s A229597](https://oeis.org/A229597) · [Definition of the transform](https://oeis.org/A229350) · [Registered statement by Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/pull/88244)
