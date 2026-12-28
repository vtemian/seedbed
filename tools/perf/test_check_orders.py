import unittest

from check_orders import collect, margins, passes
from projects import ORDERS, PROJECTS, REJECT


def report(order, cpu=2, seed=0):
    drivers = {"rust": 12, "ruff": 15, "rattle": 10, "base": 9}
    data = {"order": order, "cpu": cpu, "sha256": {d: f"{v:064x}" for d, v in drivers.items()}, "projects": {}}
    if order == "shuffle":
        data["seed"] = seed
    for name in PROJECTS:
        samples = {d: [{"ns": v, "peak_kib": v} for _ in drivers] for d, v in drivers.items()}
        rejected = [REJECT] if name == "django" else []
        data["projects"][name] = {
            "files": 1, "bytes": 4, "seedbed_tokens": 5, "rejected": rejected, "samples": samples,
        }
    return data


class CheckOrders(unittest.TestCase):
    def setUp(self):
        self.reports = [report(order, cpu) for cpu in (2, 6) for order in ORDERS]

    def test_pool_equal_rounds_and_flag_every_tie_and_loss(self):
        self.reports.extend([report("shuffle", 2, 42), report("shuffle", 6, 42)])
        for row in self.reports[-1]["projects"]["sympy"]["samples"]["rattle"]:
            row.update(ns=14, peak_kib=16)
        results = list(margins(collect(self.reports)))
        self.assertEqual(len(results), 7 * 5 * 2 * 2)
        self.assertEqual([x[:4] for x in results if x[-1] <= 0], [
            ("sympy", "shuffle-42", "ns", "rust"),
            ("sympy", "shuffle-42", "peak_kib", "rust"),
        ])

    def test_rust_time_target_and_packed_rss_allow_exact_boundaries(self):
        for run in self.reports:
            for data in run["projects"].values():
                for driver, ns in (("rattle", 90), ("rust", 100), ("ruff", 91)):
                    for row in data["samples"][driver]:
                        row["ns"] = ns
                for row in data["samples"]["base"]:
                    row["peak_kib"] = 10

        def failures():
            rows = list(margins(collect(self.reports), "base"))
            self.assertEqual(len(rows), len(ORDERS) * len(PROJECTS) * 5)
            return [r[:4] for r in rows if not passes(*r[2:], 10, "base")]

        self.assertEqual(failures(), [])
        for run in self.reports:
            if run["order"] == "size":
                for row in run["projects"]["sympy"]["samples"]["rattle"]:
                    row.update(ns=91, peak_kib=11)
        self.assertEqual(failures(), [
            ("sympy", "size", "ns", "rust"),
            ("sympy", "size", "ns", "ruff"),
            ("sympy", "size", "peak_kib", "base"),
        ])

    def test_pooled_medians_can_hide_time_and_memory_regressions_on_one_cpu(self):
        for run in self.reports:
            for project, data in run["projects"].items():
                for row in data["samples"]["base"]:
                    row["peak_kib"] = 10
                for row in data["samples"]["rust"]:
                    row["ns"] = 100
                for row in data["samples"]["ruff"]:
                    row["ns"] = 90
                for row in data["samples"]["rattle"]:
                    row["ns"] = 80
                    if run["order"] == "shuffle" and project == "django":
                        change = 1 if run["cpu"] == 2 else -1
                        row.update(ns=80 + change, peak_kib=10 + change)
        groups = collect(self.reports)

        def failures(**kwargs):
            return [r[:4] for r in margins(groups, "base", **kwargs)
                    if not passes(*r[2:], 20, "base")]

        self.assertEqual(failures(), [])
        self.assertEqual(failures(per_cpu=True), [
            ("django", "shuffle-0 cpu=2", "ns", "rust"),
            ("django", "shuffle-0 cpu=2", "peak_kib", "base"),
        ])

    def test_per_cpu_counts_a_single_cpu_only_once(self):
        groups = collect([run for run in self.reports if run["cpu"] == 6])
        self.assertEqual(list(margins(groups)), list(margins(groups, per_cpu=True)))

    def test_compact_is_a_separate_rotation_slot_with_the_same_binary(self):
        for run in self.reports:
            for data in run["projects"].values():
                samples = data["samples"]
                for rows in samples.values():
                    rows.append(rows[0])
                samples["rattle-compact"] = samples["rattle"]
        self.assertTrue(all(x[-1] > 0 for x in margins(collect(self.reports))))
        del self.reports[0]["projects"]["django"]["samples"]["rattle-compact"]
        with self.assertRaises(ValueError):
            collect(self.reports)

    def test_incomplete_or_duplicate_reports_fail(self):
        for reports in ([], self.reports[:-1], self.reports + self.reports,
                        [r for r in self.reports if r["order"] != "path"],
                        self.reports + [report("shuffle", seed=1)]):
            with self.assertRaises(ValueError):
                collect(reports)

    def test_consistently_wrong_rejections_fail(self):
        for name, rejected in (("django", []), ("django", [7]), ("django", ["wrong.py"]), ("pandas", 7)):
            with self.subTest(name=name, rejected=rejected):
                reports = [report(order) for order in ORDERS]
                for run in reports:
                    run["projects"][name]["rejected"] = rejected
                with self.assertRaisesRegex(ValueError, "unexpected rejections"):
                    collect(reports)

    def test_malformed_collections_fail_cleanly(self):
        for field in ("sha256", "projects", "samples", "rust"):
            with self.subTest(field=field):
                run = report("path")
                data = run["projects"]["django"]
                if field == "rust":
                    data["samples"][field] = {}
                elif field == "samples":
                    data[field] = []
                else:
                    run[field] = list(run[field])
                with self.assertRaisesRegex(ValueError, "expected"):
                    collect([run])

    def test_reject_drift_and_missing_measurements(self):
        for change in ("hash", "input", "sample", "rounds"):
            other = report("shuffle", seed=2)
            data = other["projects"]["pandas"]
            if change == "hash":
                other["sha256"]["ruff"] = "a" * 64
            elif change == "input":
                data["seedbed_tokens"] += 1
            elif change == "sample":
                data["samples"]["rust"][1]["ns"] = 0
            else:
                data["samples"]["rust"].pop()
            with self.assertRaises(ValueError):
                collect([r for r in self.reports if r["cpu"] == 2] + [other])
