#!/usr/bin/env python3
"""Redirect-safe CI log downloader.

The GitHub API endpoint /actions/jobs/{id}/logs returns 302 to a signed
logs.githubusercontent.com URL. urllib's default redirect handling forwards
the Authorization header on cross-host redirects, which logs.githubusercontent.com
rejects with 401. So: capture the Location without following, then fetch it
with NO auth header at all.
"""
import os
import sys
import urllib.request

TOKEN_PATH = os.path.expanduser("/home/z/my-project/.secrets/ghtoken.txt")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def main(job_id: int, out_path: str) -> None:
    token = open(TOKEN_PATH).read().strip()
    api = f"https://api.github.com/repos/kyo-oo/erdos-weak-problems/actions/jobs/{job_id}/logs"
    req = urllib.request.Request(api, headers={"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json"})
    opener = urllib.request.build_opener(NoRedirect)
    try:
        opener.open(req)
        raise SystemExit("expected 302, got direct 200 - unexpected")
    except urllib.error.HTTPError as e:
        if e.code not in (301, 302, 303, 307):
            raise SystemExit(f"unexpected status {e.code}: {e.reason}")
        loc = e.headers["Location"]

    # Fetch the signed URL with no auth header whatsoever.
    plain = urllib.request.Request(loc)  # no Authorization
    with urllib.request.urlopen(plain) as r:
        data = r.read()
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "wb") as f:
        f.write(data)
    print(f"saved {len(data)} bytes -> {out_path}")


if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
