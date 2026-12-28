<?php
// The samples are input to token_get_all only. Never include or evaluate them.
if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Use 64-bit PHP 8.5.3 with short_open_tag disabled');
}

function fixtures(): iterable {
    yield 'empty' => '';
    yield 'html' => "a\0b<? echo 'short' ?>";
    yield 'tags' => "html<?= 1 + 2 ?>\r\n<?PHP\t// comment ?>after";
    yield 'numbers' => '<?php $a = [0x7fff_ffff_ffff_ffff, 9223372036854775808, 0o7, 0b10, .25e-2];';
    yield 'namespace' => '<?php namespace App; use Foo\{A,B as C}; echo namespace\f(\A\B::class);';
    yield 'operators' => '<?php $x ??= $a?->match(...$b) |> trim(...);';
    yield 'closure' => '<?php $f = static fn(A&B $x): ?C => $x->f(name: 1);';
    yield 'control' => '<?php foreach ($xs as &$x): if ($x) continue; else break; endforeach;';
    yield 'generator' => '<?php function g() { try { yield /**/ from []; } finally { yield 1 => 2; } }';
    yield 'enum' => '<?php #[A] enum E: string { case C = "é"; } echo match ($x) { E::C => 1, default => 2 };';
    yield 'hooks' => '<?php class C { public private(set) int $x { get => $this->x; set => $value; } }';
    yield 'string' => '<?php echo "$x[1] {$obj->f("hi")} $a?->name";';
    yield 'documents' => "<?php echo <<<E\r\n  \$a\r\n  E, <<<'N'\n  \$b\n  N;";
    yield 'opaque' => "<?php __halt_compiler();\0<?php '";
    yield 'bad-number' => '<?php 08;';
    yield 'bad-comparison' => '<?php 1 < 2 < 3;';
    yield 'bad-declare' => '<?php declare(ticks=1, encoding=some_name);';
    yield 'bad-modifiers' => '<?php class A { abstract final function f(); }';
    yield 'bad-offset' => '<?php echo "$x[ bad]";';
    yield 'bad-indent' => "<?php echo <<<X\n a\n  X;";
    yield 'bad-eof' => '<?php if ($x) {';
    yield 'bad-comment' => '<?php /*';
}

function corpus(string $root): iterable {
    $files = new RecursiveIteratorIterator(new RecursiveDirectoryIterator($root));
    foreach ($files as $file) {
        if ($file->getExtension() !== 'phpt') continue;
        $text = file_get_contents($file);
        if (preg_match('/^--FILE--\R(.*?)^--[A-Z_]+--/ms', $text, $m) && strlen($m[1]) <= 32000) {
            yield $file->getPathname() => $m[1];
        }
    }
}

$count = 0;
foreach (isset($argv[1]) ? corpus($argv[1]) : fixtures() as $name => $source) {
    $accepted = true;
    try {
        token_get_all($source, TOKEN_PARSE);
    } catch (ParseError | CompileError $error) {
        $accepted = false;
    }
    if (!isset($argv[1]) && $accepted === str_starts_with($name, 'bad-')) {
        throw new RuntimeException("Unexpected PHP verdict for $name");
    }
    $tokens = [];
    $start = 0;
    foreach (token_get_all($source) as $token) {
        [$kind, $text] = is_array($token) ? $token : [ord($token), $token];
        $end = $start + strlen($text);
        $tokens[] = [$kind, $start, $end];
        $start = $end;
    }
    $tokens[] = [0, $start, $start];
    echo json_encode([$name, base64_encode($source), $accepted, $tokens], JSON_THROW_ON_ERROR), "\n";
    $count++;
}
echo json_encode($count), "\n";
