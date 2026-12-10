#!/usr/bin/env python3
"""Oracle generator for the io/os golden date tests.

Expected values come from Python's datetime (UTC), never from the
compiler. Regenerates tests/golden/stdlib/os_dates.xp and
os_dates.expected. Run: python3 tests/gen/gen_io_os_tests.py
"""
import datetime, os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "golden", "stdlib")

EPOCH = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)

def date_of_ms(ms):
    dt = EPOCH + datetime.timedelta(milliseconds=ms)
    # Manual zero-padded formatting: strftime("%Y") does not pad
    # years < 1000 on Linux, but the module's format is fixed-width.
    return f"{dt.year:04d}-{dt.month:02d}-{dt.day:02d}"

def ms_of_date(s):
    dt = datetime.datetime.strptime(s, "%Y-%m-%d").replace(tzinfo=datetime.timezone.utc)
    return int((dt - EPOCH).total_seconds() * 1000)

TIMESTAMPS = [0, 86400000, -86400000, -1, 1712345678000, 951782400000,
              4102444800000, -2208988800000, 1234567890000, 1709164800000,
              253370764800000, -62135596800000]
DATES = ["1970-01-01", "2024-04-05", "2024-02-29", "2000-02-29",
         "1900-03-01", "2100-01-01", "1969-12-31", "0001-01-01"]
INVALID = ["2023-02-29", "1900-02-29", "2024-13-01", "2024-00-10",
           "2024-04-31", "not-a-date", "2024/04/05", "2024-4-5", ""]

lines = []
exp = []
lines.append('~link "os"')
lines.append('')
lines.append('pulse show_ts(ms: int) { beam f"{ms} -> {os_timestamp_to_date(ms)}" }')
lines.append('pulse show_d(s: str) {')
lines.append('    probe os_date_to_timestamp(s) {')
lines.append('        diverge Result.Ok(v) -> beam f"{s} -> {v} rt {os_timestamp_to_date(v)}"')
lines.append('        diverge Result.Err(e) -> beam f"{s} -> err {e.kind}"')
lines.append('    }')
lines.append('}')
lines.append('pulse main() {')
for ms in TIMESTAMPS:
    lines.append(f'    show_ts({ms})')
    exp.append(f"{ms} -> {date_of_ms(ms)}")
for s in DATES:
    lines.append(f'    show_d("{s}")')
    exp.append(f"{s} -> {ms_of_date(s)} rt {s}")
for s in INVALID:
    lines.append(f'    show_d("{s}")')
    exp.append(f"{s} -> err 7")
lines.append('}')

with open(os.path.join(OUT, "os_dates.xp"), "w") as f:
    f.write("\n".join(lines) + "\n")
with open(os.path.join(OUT, "os_dates.expected"), "w") as f:
    f.write("\n".join(exp) + "\n")
print(f"os_dates: {len(exp)} oracle lines")
