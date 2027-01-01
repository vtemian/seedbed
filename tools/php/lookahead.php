<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

function probe(int $mode, string $suffix, bool $valid = false): void
{
    [$prefix, $word, $index] = match ($mode) {
        0, 4 => ['<?php $a ', '&', 3],
        1 => ['<?php ', 'YiELd', 1],
        2 => ['<?php ', 'eNUm', 1],
        3 => ['<?php class C { ', '', 7],
    };
    $src = $prefix . $word . $suffix . ($mode === 3 ? ' int $x; }' : '');
    $raw = token_get_all($src);
    [$kind, $text, $line] = $raw[$index];
    if ($line !== 1 || !str_starts_with($text, $word) || !str_starts_with($word . $suffix, $text)) {
        throw new RuntimeException('Unexpected raw token for ' . bin2hex($src));
    }
    $parsed = false;
    try {
        if (token_get_all($src, TOKEN_PARSE) !== $raw) {
            throw new RuntimeException('Unexpected parser feedback for ' . bin2hex($src));
        }
        $parsed = true;
    } catch (ParseError $e) {
        if ($valid) {
            throw $e;
        }
    }
    $start = strlen($prefix . $word);
    $stop = strlen($prefix . $text);
    echo implode(' ', [$mode, $start, $kind, $stop, (int) $parsed, ...unpack('C*', $src)]), "\n";
}

function variants(string $word): Generator
{
    $letters = [];
    for ($i = 0; $i < strlen($word); ++$i) {
        if ($word[$i] >= 'a' && $word[$i] <= 'z') {
            $letters[] = $i;
        }
    }
    for ($mask = 0; $mask < (1 << count($letters)); ++$mask) {
        $variant = $word;
        foreach ($letters as $bit => $i) {
            if (($mask >> $bit) & 1) {
                $variant[$i] = strtoupper($word[$i]);
            }
        }
        yield $variant;
    }
}

for ($i = 0; $i < 256; ++$i) {
    $byte = chr($i);
    probe(0, ' ' . $byte . '$b;');
    probe(0, ' ' . $byte . '...$b;');
    probe(0, ' ..' . $byte . 'x;');
    probe(1, ' FrOm' . $byte . '$x;');
    probe(1, ' /*' . $byte . '*/from $x;');
    probe(1, ' #' . $byte . "\nfrom 1;");
    probe(2, ' ' . $byte . ' {}');
    probe(2, ' exten' . $byte . 'sX {}');
    probe(2, ' implemen' . $byte . 'sY {}');
}
foreach (['extends', 'implements'] as $name) {
    foreach (variants($name) as $letters) {
        probe(2, ' ' . $letters . 'X {}');
        probe(2, "#\nA\n" . $letters . ' {}');
    }
}
foreach (["#\n", "#\nabc\n", "#\nabc", "#\r\nabc\n", "#\rabc\r", "#\n#[A]\n", "#[A]\n", "//?>\n", "//",
          "/*/", "/***/", "/**/*/", "#\n/*\n*/", "/*\0*/", "/*a*///b\n#c\r", "#\nfrom 1\n", "#\nextendsx\n", "#\n/*\nfrom\n*/"] as $gap) {
    probe(0, $gap . '$b;');
    probe(0, $gap . '...$b;');
    probe(1, $gap . 'from $x;');
    probe(2, $gap . 'C {}');
    probe(2, $gap . 'implementsQ {}');
}
probe(0, '$b;');
probe(0, '...$b;');
probe(1, ' from');
probe(1, ' from\\Name;');
probe(1, ' fromx;');
probe(2, ';');

foreach (["", "#\n", "#\nabc\n", "#\nabc", "#\r\nabc\n", "#\rabc\r", "#\n#[A]\n", "#[A]\n",
          "//?>\n", "//", "/*/", "/***/", "/**/*/", "#\n/*\n*/", "/*\0*/", "/*a*///b\n#c\r"] as $gap) {
    probe(4, ' ' . $gap . '$b;');
}
for ($n = 0; $n < 65536; ++$n) {
    $pair = pack('n', $n);
    if (str_contains($pair, '$')) {
        continue;
    }
    foreach ([$pair, '#' . $pair . "\n", '//' . $pair . "\n", '/*' . $pair . '*/'] as $gap) {
        probe(4, ' ' . $gap . '$b;');
    }
}

foreach (['private', 'protected', 'public'] as $name) {
    foreach (variants($name . '(set)') as $text) {
        probe(3, $text, true);
    }
    for ($i = 0; $i < 5; ++$i) {
        for ($b = 0; $b < 256; ++$b) {
            $suffix = '(set)';
            $suffix[$i] = chr($b);
            probe(3, $name . $suffix);
        }
    }
    foreach (['', '(set', ' (set)', '( set)', '(set )', '/**/(set)', '(set)x', '(set)\\X', "\x08set\t"] as $suffix) {
        probe(3, $name . $suffix);
    }
}
