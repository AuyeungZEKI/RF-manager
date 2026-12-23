#!/bin/bash
# 双击运行：启动参考文献管理器本地助手（Zotero / 茉莉花补全）
cd "$(dirname "$0")" || exit 1
PY=""
for c in /usr/bin/python3 /usr/local/bin/python3 /opt/homebrew/bin/python3 python3; do
  if command -v "$c" >/dev/null 2>&1 && "$c" -c 'import sys; sys.exit(0 if sys.version_info >= (3, 7) else 1)' 2>/dev/null; then
    PY="$c"; break
  fi
done
if [ -z "$PY" ]; then
  echo "未找到 Python 3.7 及以上版本。请先安装 Python 3（https://www.python.org/downloads/）后再双击运行。"
  read -r -n 1 -p "按任意键关闭…"
  exit 1
fi
"$PY" "helper/bridge.py" "$@"
