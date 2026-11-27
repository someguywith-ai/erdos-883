import Erdos883.CnMain
import Erdos883.CnLift
import Erdos883.CnCerts4.Q1703
import Erdos883.CnCerts4.Q1709
import Erdos883.CnCerts4.Q1715
import Erdos883.CnCerts4.Q1721
import Erdos883.CnCerts4.Q1727
import Erdos883.CnCerts4.Q1733
import Erdos883.CnCerts4.Q1739
import Erdos883.CnCerts4.Q1745

/-!
# Erdős #883 up to 1750 via the m-range / family-C checker (agent L12)

`n ≤ 1700`: `Cn.mainConjectureUpTo_1700` (agents L6/L8). `1701 ≤ n ≤ 1750`: interval certificates
`[6k-1, 6k+1]` checked by `CnP4.statement_of_boxOK4` (Erdos883/CnCheck4.lean); other `n` by L7's lifts.
-/

namespace Erdos883
namespace CnP4

open Erdos883.Cn

theorem mainConjectureUpTo_Q1750 : MainConjectureUpTo 1750 := by
  have u1700 : MainConjectureUpTo 1700 := mainConjectureUpTo_1700
  have u1701 : MainConjectureUpTo 1701 := upTo_succ_nonunit u1700 (by decide) (by decide)
  have u1702 : MainConjectureUpTo 1702 := upTo_succ_nonunit u1701 (by decide) (by decide)
  have u1703 : MainConjectureUpTo 1703 := upTo_succ u1702 (Q1703.statement 1703 (by norm_num) (by norm_num))
  have u1704 : MainConjectureUpTo 1704 := upTo_succ u1703 (Q1703.statement 1704 (by norm_num) (by norm_num))
  have u1705 : MainConjectureUpTo 1705 := upTo_succ u1704 (Q1703.statement 1705 (by norm_num) (by norm_num))
  have u1706 : MainConjectureUpTo 1706 := upTo_succ_nonunit u1705 (by decide) (by decide)
  have u1707 : MainConjectureUpTo 1707 := upTo_succ_nonunit u1706 (by decide) (by decide)
  have u1708 : MainConjectureUpTo 1708 := upTo_succ_nonunit u1707 (by decide) (by decide)
  have u1709 : MainConjectureUpTo 1709 := upTo_succ u1708 (Q1709.statement 1709 (by norm_num) (by norm_num))
  have u1710 : MainConjectureUpTo 1710 := upTo_succ u1709 (Q1709.statement 1710 (by norm_num) (by norm_num))
  have u1711 : MainConjectureUpTo 1711 := upTo_succ u1710 (Q1709.statement 1711 (by norm_num) (by norm_num))
  have u1712 : MainConjectureUpTo 1712 := upTo_succ_nonunit u1711 (by decide) (by decide)
  have u1713 : MainConjectureUpTo 1713 := upTo_succ_nonunit u1712 (by decide) (by decide)
  have u1714 : MainConjectureUpTo 1714 := upTo_succ_nonunit u1713 (by decide) (by decide)
  have u1715 : MainConjectureUpTo 1715 := upTo_succ u1714 (Q1715.statement 1715 (by norm_num) (by norm_num))
  have u1716 : MainConjectureUpTo 1716 := upTo_succ u1715 (Q1715.statement 1716 (by norm_num) (by norm_num))
  have u1717 : MainConjectureUpTo 1717 := upTo_succ u1716 (Q1715.statement 1717 (by norm_num) (by norm_num))
  have u1718 : MainConjectureUpTo 1718 := upTo_succ_nonunit u1717 (by decide) (by decide)
  have u1719 : MainConjectureUpTo 1719 := upTo_succ_nonunit u1718 (by decide) (by decide)
  have u1720 : MainConjectureUpTo 1720 := upTo_succ_nonunit u1719 (by decide) (by decide)
  have u1721 : MainConjectureUpTo 1721 := upTo_succ u1720 (Q1721.statement 1721 (by norm_num) (by norm_num))
  have u1722 : MainConjectureUpTo 1722 := upTo_succ u1721 (Q1721.statement 1722 (by norm_num) (by norm_num))
  have u1723 : MainConjectureUpTo 1723 := upTo_succ u1722 (Q1721.statement 1723 (by norm_num) (by norm_num))
  have u1724 : MainConjectureUpTo 1724 := upTo_succ_nonunit u1723 (by decide) (by decide)
  have u1725 : MainConjectureUpTo 1725 := upTo_succ_nonunit u1724 (by decide) (by decide)
  have u1726 : MainConjectureUpTo 1726 := upTo_succ_nonunit u1725 (by decide) (by decide)
  have u1727 : MainConjectureUpTo 1727 := upTo_succ u1726 (Q1727.statement 1727 (by norm_num) (by norm_num))
  have u1728 : MainConjectureUpTo 1728 := upTo_succ u1727 (Q1727.statement 1728 (by norm_num) (by norm_num))
  have u1729 : MainConjectureUpTo 1729 := upTo_succ u1728 (Q1727.statement 1729 (by norm_num) (by norm_num))
  have u1730 : MainConjectureUpTo 1730 := upTo_succ_nonunit u1729 (by decide) (by decide)
  have u1731 : MainConjectureUpTo 1731 := upTo_succ_nonunit u1730 (by decide) (by decide)
  have u1732 : MainConjectureUpTo 1732 := upTo_succ_nonunit u1731 (by decide) (by decide)
  have u1733 : MainConjectureUpTo 1733 := upTo_succ u1732 (Q1733.statement 1733 (by norm_num) (by norm_num))
  have u1734 : MainConjectureUpTo 1734 := upTo_succ u1733 (Q1733.statement 1734 (by norm_num) (by norm_num))
  have u1735 : MainConjectureUpTo 1735 := upTo_succ u1734 (Q1733.statement 1735 (by norm_num) (by norm_num))
  have u1736 : MainConjectureUpTo 1736 := upTo_succ_nonunit u1735 (by decide) (by decide)
  have u1737 : MainConjectureUpTo 1737 := upTo_succ_nonunit u1736 (by decide) (by decide)
  have u1738 : MainConjectureUpTo 1738 := upTo_succ_nonunit u1737 (by decide) (by decide)
  have u1739 : MainConjectureUpTo 1739 := upTo_succ u1738 (Q1739.statement 1739 (by norm_num) (by norm_num))
  have u1740 : MainConjectureUpTo 1740 := upTo_succ u1739 (Q1739.statement 1740 (by norm_num) (by norm_num))
  have u1741 : MainConjectureUpTo 1741 := upTo_succ u1740 (Q1739.statement 1741 (by norm_num) (by norm_num))
  have u1742 : MainConjectureUpTo 1742 := upTo_succ_nonunit u1741 (by decide) (by decide)
  have u1743 : MainConjectureUpTo 1743 := upTo_succ_nonunit u1742 (by decide) (by decide)
  have u1744 : MainConjectureUpTo 1744 := upTo_succ_nonunit u1743 (by decide) (by decide)
  have u1745 : MainConjectureUpTo 1745 := upTo_succ u1744 (Q1745.statement 1745 (by norm_num) (by norm_num))
  have u1746 : MainConjectureUpTo 1746 := upTo_succ u1745 (Q1745.statement 1746 (by norm_num) (by norm_num))
  have u1747 : MainConjectureUpTo 1747 := upTo_succ u1746 (Q1745.statement 1747 (by norm_num) (by norm_num))
  have u1748 : MainConjectureUpTo 1748 := upTo_succ_nonunit u1747 (by decide) (by decide)
  have u1749 : MainConjectureUpTo 1749 := upTo_succ_nonunit u1748 (by decide) (by decide)
  have u1750 : MainConjectureUpTo 1750 := upTo_succ_nonunit u1749 (by decide) (by decide)
  exact u1750

end CnP4
end Erdos883
