import Erdos883.CnMain
import Erdos883.CnLift
import Erdos883.CnPCerts.G0701
import Erdos883.CnPCerts.G0707
import Erdos883.CnPCerts.G0713
import Erdos883.CnPCerts.G0719
import Erdos883.CnPCerts.G0725
import Erdos883.CnPCerts.G0731
import Erdos883.CnPCerts.G0737
import Erdos883.CnPCerts.G0743
import Erdos883.CnPCerts.G0749
import Erdos883.CnPCerts.G0755
import Erdos883.CnPCerts.G0761
import Erdos883.CnPCerts.G0767
import Erdos883.CnPCerts.G0773
import Erdos883.CnPCerts.G0779
import Erdos883.CnPCerts.G0785
import Erdos883.CnPCerts.G0791
import Erdos883.CnPCerts.G0797
import Erdos883.CnPCerts.I0605
import Erdos883.CnPCerts.I0611
import Erdos883.CnPCerts.I0617
import Erdos883.CnPCerts.I0623
import Erdos883.CnPCerts.I0629
import Erdos883.CnPCerts.I0635
import Erdos883.CnPCerts.I0641
import Erdos883.CnPCerts.I0647
import Erdos883.CnPCerts.I0653
import Erdos883.CnPCerts.I0659
import Erdos883.CnPCerts.I0665
import Erdos883.CnPCerts.I0671
import Erdos883.CnPCerts.I0677
import Erdos883.CnPCerts.I0683
import Erdos883.CnPCerts.I0689
import Erdos883.CnPCerts.I0695

/-!
# Erdős #883 for all `n ≤ 800` via mode P (agent L10)

`n ≤ 600`: agent L6's `Cn.mainConjectureUpTo_600`. `601 ≤ n ≤ 800`: the verified mode-P checker
(Erdos883/CnPCheck.lean, sieve pool bounds of agent L4), one interval certificate per
`[6k-1, 6k+1]` (Erdos883/CnPCerts/I*.lean, all `m`), the other `n` by L7's lift lemmas
(Erdos883/CnLift.lean).
-/

namespace Erdos883
namespace CnP

open Erdos883.Cn

theorem mainConjectureUpTo_P800 : MainConjectureUpTo 800 := by
  have u601 : MainConjectureUpTo 601 := upTo_succ_prime mainConjectureUpTo_600 (by decide) (by decide) (by decide) (by decide +kernel)
  have u602 : MainConjectureUpTo 602 := upTo_succ_nonunit u601 (by decide) (by decide)
  have u603 : MainConjectureUpTo 603 := upTo_succ_nonunit u602 (by decide) (by decide)
  have u604 : MainConjectureUpTo 604 := upTo_succ_nonunit u603 (by decide) (by decide)
  have u605 : MainConjectureUpTo 605 := upTo_succ u604 (I0605.statement 605 (by norm_num) (by norm_num))
  have u606 : MainConjectureUpTo 606 := upTo_succ u605 (I0605.statement 606 (by norm_num) (by norm_num))
  have u607 : MainConjectureUpTo 607 := upTo_succ u606 (I0605.statement 607 (by norm_num) (by norm_num))
  have u608 : MainConjectureUpTo 608 := upTo_succ_nonunit u607 (by decide) (by decide)
  have u609 : MainConjectureUpTo 609 := upTo_succ_nonunit u608 (by decide) (by decide)
  have u610 : MainConjectureUpTo 610 := upTo_succ_nonunit u609 (by decide) (by decide)
  have u611 : MainConjectureUpTo 611 := upTo_succ u610 (I0611.statement 611 (by norm_num) (by norm_num))
  have u612 : MainConjectureUpTo 612 := upTo_succ u611 (I0611.statement 612 (by norm_num) (by norm_num))
  have u613 : MainConjectureUpTo 613 := upTo_succ u612 (I0611.statement 613 (by norm_num) (by norm_num))
  have u614 : MainConjectureUpTo 614 := upTo_succ_nonunit u613 (by decide) (by decide)
  have u615 : MainConjectureUpTo 615 := upTo_succ_nonunit u614 (by decide) (by decide)
  have u616 : MainConjectureUpTo 616 := upTo_succ_nonunit u615 (by decide) (by decide)
  have u617 : MainConjectureUpTo 617 := upTo_succ u616 (I0617.statement 617 (by norm_num) (by norm_num))
  have u618 : MainConjectureUpTo 618 := upTo_succ u617 (I0617.statement 618 (by norm_num) (by norm_num))
  have u619 : MainConjectureUpTo 619 := upTo_succ u618 (I0617.statement 619 (by norm_num) (by norm_num))
  have u620 : MainConjectureUpTo 620 := upTo_succ_nonunit u619 (by decide) (by decide)
  have u621 : MainConjectureUpTo 621 := upTo_succ_nonunit u620 (by decide) (by decide)
  have u622 : MainConjectureUpTo 622 := upTo_succ_nonunit u621 (by decide) (by decide)
  have u623 : MainConjectureUpTo 623 := upTo_succ u622 (I0623.statement 623 (by norm_num) (by norm_num))
  have u624 : MainConjectureUpTo 624 := upTo_succ u623 (I0623.statement 624 (by norm_num) (by norm_num))
  have u625 : MainConjectureUpTo 625 := upTo_succ u624 (I0623.statement 625 (by norm_num) (by norm_num))
  have u626 : MainConjectureUpTo 626 := upTo_succ_nonunit u625 (by decide) (by decide)
  have u627 : MainConjectureUpTo 627 := upTo_succ_nonunit u626 (by decide) (by decide)
  have u628 : MainConjectureUpTo 628 := upTo_succ_nonunit u627 (by decide) (by decide)
  have u629 : MainConjectureUpTo 629 := upTo_succ u628 (I0629.statement 629 (by norm_num) (by norm_num))
  have u630 : MainConjectureUpTo 630 := upTo_succ u629 (I0629.statement 630 (by norm_num) (by norm_num))
  have u631 : MainConjectureUpTo 631 := upTo_succ u630 (I0629.statement 631 (by norm_num) (by norm_num))
  have u632 : MainConjectureUpTo 632 := upTo_succ_nonunit u631 (by decide) (by decide)
  have u633 : MainConjectureUpTo 633 := upTo_succ_nonunit u632 (by decide) (by decide)
  have u634 : MainConjectureUpTo 634 := upTo_succ_nonunit u633 (by decide) (by decide)
  have u635 : MainConjectureUpTo 635 := upTo_succ u634 (I0635.statement 635 (by norm_num) (by norm_num))
  have u636 : MainConjectureUpTo 636 := upTo_succ u635 (I0635.statement 636 (by norm_num) (by norm_num))
  have u637 : MainConjectureUpTo 637 := upTo_succ u636 (I0635.statement 637 (by norm_num) (by norm_num))
  have u638 : MainConjectureUpTo 638 := upTo_succ_nonunit u637 (by decide) (by decide)
  have u639 : MainConjectureUpTo 639 := upTo_succ_nonunit u638 (by decide) (by decide)
  have u640 : MainConjectureUpTo 640 := upTo_succ_nonunit u639 (by decide) (by decide)
  have u641 : MainConjectureUpTo 641 := upTo_succ u640 (I0641.statement 641 (by norm_num) (by norm_num))
  have u642 : MainConjectureUpTo 642 := upTo_succ u641 (I0641.statement 642 (by norm_num) (by norm_num))
  have u643 : MainConjectureUpTo 643 := upTo_succ u642 (I0641.statement 643 (by norm_num) (by norm_num))
  have u644 : MainConjectureUpTo 644 := upTo_succ_nonunit u643 (by decide) (by decide)
  have u645 : MainConjectureUpTo 645 := upTo_succ_nonunit u644 (by decide) (by decide)
  have u646 : MainConjectureUpTo 646 := upTo_succ_nonunit u645 (by decide) (by decide)
  have u647 : MainConjectureUpTo 647 := upTo_succ u646 (I0647.statement 647 (by norm_num) (by norm_num))
  have u648 : MainConjectureUpTo 648 := upTo_succ u647 (I0647.statement 648 (by norm_num) (by norm_num))
  have u649 : MainConjectureUpTo 649 := upTo_succ u648 (I0647.statement 649 (by norm_num) (by norm_num))
  have u650 : MainConjectureUpTo 650 := upTo_succ_nonunit u649 (by decide) (by decide)
  have u651 : MainConjectureUpTo 651 := upTo_succ_nonunit u650 (by decide) (by decide)
  have u652 : MainConjectureUpTo 652 := upTo_succ_nonunit u651 (by decide) (by decide)
  have u653 : MainConjectureUpTo 653 := upTo_succ u652 (I0653.statement 653 (by norm_num) (by norm_num))
  have u654 : MainConjectureUpTo 654 := upTo_succ u653 (I0653.statement 654 (by norm_num) (by norm_num))
  have u655 : MainConjectureUpTo 655 := upTo_succ u654 (I0653.statement 655 (by norm_num) (by norm_num))
  have u656 : MainConjectureUpTo 656 := upTo_succ_nonunit u655 (by decide) (by decide)
  have u657 : MainConjectureUpTo 657 := upTo_succ_nonunit u656 (by decide) (by decide)
  have u658 : MainConjectureUpTo 658 := upTo_succ_nonunit u657 (by decide) (by decide)
  have u659 : MainConjectureUpTo 659 := upTo_succ u658 (I0659.statement 659 (by norm_num) (by norm_num))
  have u660 : MainConjectureUpTo 660 := upTo_succ u659 (I0659.statement 660 (by norm_num) (by norm_num))
  have u661 : MainConjectureUpTo 661 := upTo_succ u660 (I0659.statement 661 (by norm_num) (by norm_num))
  have u662 : MainConjectureUpTo 662 := upTo_succ_nonunit u661 (by decide) (by decide)
  have u663 : MainConjectureUpTo 663 := upTo_succ_nonunit u662 (by decide) (by decide)
  have u664 : MainConjectureUpTo 664 := upTo_succ_nonunit u663 (by decide) (by decide)
  have u665 : MainConjectureUpTo 665 := upTo_succ u664 (I0665.statement 665 (by norm_num) (by norm_num))
  have u666 : MainConjectureUpTo 666 := upTo_succ u665 (I0665.statement 666 (by norm_num) (by norm_num))
  have u667 : MainConjectureUpTo 667 := upTo_succ u666 (I0665.statement 667 (by norm_num) (by norm_num))
  have u668 : MainConjectureUpTo 668 := upTo_succ_nonunit u667 (by decide) (by decide)
  have u669 : MainConjectureUpTo 669 := upTo_succ_nonunit u668 (by decide) (by decide)
  have u670 : MainConjectureUpTo 670 := upTo_succ_nonunit u669 (by decide) (by decide)
  have u671 : MainConjectureUpTo 671 := upTo_succ u670 (I0671.statement 671 (by norm_num) (by norm_num))
  have u672 : MainConjectureUpTo 672 := upTo_succ u671 (I0671.statement 672 (by norm_num) (by norm_num))
  have u673 : MainConjectureUpTo 673 := upTo_succ u672 (I0671.statement 673 (by norm_num) (by norm_num))
  have u674 : MainConjectureUpTo 674 := upTo_succ_nonunit u673 (by decide) (by decide)
  have u675 : MainConjectureUpTo 675 := upTo_succ_nonunit u674 (by decide) (by decide)
  have u676 : MainConjectureUpTo 676 := upTo_succ_nonunit u675 (by decide) (by decide)
  have u677 : MainConjectureUpTo 677 := upTo_succ u676 (I0677.statement 677 (by norm_num) (by norm_num))
  have u678 : MainConjectureUpTo 678 := upTo_succ u677 (I0677.statement 678 (by norm_num) (by norm_num))
  have u679 : MainConjectureUpTo 679 := upTo_succ u678 (I0677.statement 679 (by norm_num) (by norm_num))
  have u680 : MainConjectureUpTo 680 := upTo_succ_nonunit u679 (by decide) (by decide)
  have u681 : MainConjectureUpTo 681 := upTo_succ_nonunit u680 (by decide) (by decide)
  have u682 : MainConjectureUpTo 682 := upTo_succ_nonunit u681 (by decide) (by decide)
  have u683 : MainConjectureUpTo 683 := upTo_succ u682 (I0683.statement 683 (by norm_num) (by norm_num))
  have u684 : MainConjectureUpTo 684 := upTo_succ u683 (I0683.statement 684 (by norm_num) (by norm_num))
  have u685 : MainConjectureUpTo 685 := upTo_succ u684 (I0683.statement 685 (by norm_num) (by norm_num))
  have u686 : MainConjectureUpTo 686 := upTo_succ_nonunit u685 (by decide) (by decide)
  have u687 : MainConjectureUpTo 687 := upTo_succ_nonunit u686 (by decide) (by decide)
  have u688 : MainConjectureUpTo 688 := upTo_succ_nonunit u687 (by decide) (by decide)
  have u689 : MainConjectureUpTo 689 := upTo_succ u688 (I0689.statement 689 (by norm_num) (by norm_num))
  have u690 : MainConjectureUpTo 690 := upTo_succ u689 (I0689.statement 690 (by norm_num) (by norm_num))
  have u691 : MainConjectureUpTo 691 := upTo_succ u690 (I0689.statement 691 (by norm_num) (by norm_num))
  have u692 : MainConjectureUpTo 692 := upTo_succ_nonunit u691 (by decide) (by decide)
  have u693 : MainConjectureUpTo 693 := upTo_succ_nonunit u692 (by decide) (by decide)
  have u694 : MainConjectureUpTo 694 := upTo_succ_nonunit u693 (by decide) (by decide)
  have u695 : MainConjectureUpTo 695 := upTo_succ u694 (I0695.statement 695 (by norm_num) (by norm_num))
  have u696 : MainConjectureUpTo 696 := upTo_succ u695 (I0695.statement 696 (by norm_num) (by norm_num))
  have u697 : MainConjectureUpTo 697 := upTo_succ u696 (I0695.statement 697 (by norm_num) (by norm_num))
  have u698 : MainConjectureUpTo 698 := upTo_succ_nonunit u697 (by decide) (by decide)
  have u699 : MainConjectureUpTo 699 := upTo_succ_nonunit u698 (by decide) (by decide)
  have u700 : MainConjectureUpTo 700 := upTo_succ_nonunit u699 (by decide) (by decide)
  have u701 : MainConjectureUpTo 701 := upTo_succ u700 (G0701.statement 701 (by norm_num) (by norm_num))
  have u702 : MainConjectureUpTo 702 := upTo_succ u701 (G0701.statement 702 (by norm_num) (by norm_num))
  have u703 : MainConjectureUpTo 703 := upTo_succ u702 (G0701.statement 703 (by norm_num) (by norm_num))
  have u704 : MainConjectureUpTo 704 := upTo_succ_nonunit u703 (by decide) (by decide)
  have u705 : MainConjectureUpTo 705 := upTo_succ_nonunit u704 (by decide) (by decide)
  have u706 : MainConjectureUpTo 706 := upTo_succ_nonunit u705 (by decide) (by decide)
  have u707 : MainConjectureUpTo 707 := upTo_succ u706 (G0707.statement 707 (by norm_num) (by norm_num))
  have u708 : MainConjectureUpTo 708 := upTo_succ u707 (G0707.statement 708 (by norm_num) (by norm_num))
  have u709 : MainConjectureUpTo 709 := upTo_succ u708 (G0707.statement 709 (by norm_num) (by norm_num))
  have u710 : MainConjectureUpTo 710 := upTo_succ_nonunit u709 (by decide) (by decide)
  have u711 : MainConjectureUpTo 711 := upTo_succ_nonunit u710 (by decide) (by decide)
  have u712 : MainConjectureUpTo 712 := upTo_succ_nonunit u711 (by decide) (by decide)
  have u713 : MainConjectureUpTo 713 := upTo_succ u712 (G0713.statement 713 (by norm_num) (by norm_num))
  have u714 : MainConjectureUpTo 714 := upTo_succ u713 (G0713.statement 714 (by norm_num) (by norm_num))
  have u715 : MainConjectureUpTo 715 := upTo_succ u714 (G0713.statement 715 (by norm_num) (by norm_num))
  have u716 : MainConjectureUpTo 716 := upTo_succ_nonunit u715 (by decide) (by decide)
  have u717 : MainConjectureUpTo 717 := upTo_succ_nonunit u716 (by decide) (by decide)
  have u718 : MainConjectureUpTo 718 := upTo_succ_nonunit u717 (by decide) (by decide)
  have u719 : MainConjectureUpTo 719 := upTo_succ u718 (G0719.statement 719 (by norm_num) (by norm_num))
  have u720 : MainConjectureUpTo 720 := upTo_succ u719 (G0719.statement 720 (by norm_num) (by norm_num))
  have u721 : MainConjectureUpTo 721 := upTo_succ u720 (G0719.statement 721 (by norm_num) (by norm_num))
  have u722 : MainConjectureUpTo 722 := upTo_succ_nonunit u721 (by decide) (by decide)
  have u723 : MainConjectureUpTo 723 := upTo_succ_nonunit u722 (by decide) (by decide)
  have u724 : MainConjectureUpTo 724 := upTo_succ_nonunit u723 (by decide) (by decide)
  have u725 : MainConjectureUpTo 725 := upTo_succ u724 (G0725.statement 725 (by norm_num) (by norm_num))
  have u726 : MainConjectureUpTo 726 := upTo_succ u725 (G0725.statement 726 (by norm_num) (by norm_num))
  have u727 : MainConjectureUpTo 727 := upTo_succ u726 (G0725.statement 727 (by norm_num) (by norm_num))
  have u728 : MainConjectureUpTo 728 := upTo_succ_nonunit u727 (by decide) (by decide)
  have u729 : MainConjectureUpTo 729 := upTo_succ_nonunit u728 (by decide) (by decide)
  have u730 : MainConjectureUpTo 730 := upTo_succ_nonunit u729 (by decide) (by decide)
  have u731 : MainConjectureUpTo 731 := upTo_succ u730 (G0731.statement 731 (by norm_num) (by norm_num))
  have u732 : MainConjectureUpTo 732 := upTo_succ u731 (G0731.statement 732 (by norm_num) (by norm_num))
  have u733 : MainConjectureUpTo 733 := upTo_succ u732 (G0731.statement 733 (by norm_num) (by norm_num))
  have u734 : MainConjectureUpTo 734 := upTo_succ_nonunit u733 (by decide) (by decide)
  have u735 : MainConjectureUpTo 735 := upTo_succ_nonunit u734 (by decide) (by decide)
  have u736 : MainConjectureUpTo 736 := upTo_succ_nonunit u735 (by decide) (by decide)
  have u737 : MainConjectureUpTo 737 := upTo_succ u736 (G0737.statement 737 (by norm_num) (by norm_num))
  have u738 : MainConjectureUpTo 738 := upTo_succ u737 (G0737.statement 738 (by norm_num) (by norm_num))
  have u739 : MainConjectureUpTo 739 := upTo_succ u738 (G0737.statement 739 (by norm_num) (by norm_num))
  have u740 : MainConjectureUpTo 740 := upTo_succ_nonunit u739 (by decide) (by decide)
  have u741 : MainConjectureUpTo 741 := upTo_succ_nonunit u740 (by decide) (by decide)
  have u742 : MainConjectureUpTo 742 := upTo_succ_nonunit u741 (by decide) (by decide)
  have u743 : MainConjectureUpTo 743 := upTo_succ u742 (G0743.statement 743 (by norm_num) (by norm_num))
  have u744 : MainConjectureUpTo 744 := upTo_succ u743 (G0743.statement 744 (by norm_num) (by norm_num))
  have u745 : MainConjectureUpTo 745 := upTo_succ u744 (G0743.statement 745 (by norm_num) (by norm_num))
  have u746 : MainConjectureUpTo 746 := upTo_succ_nonunit u745 (by decide) (by decide)
  have u747 : MainConjectureUpTo 747 := upTo_succ_nonunit u746 (by decide) (by decide)
  have u748 : MainConjectureUpTo 748 := upTo_succ_nonunit u747 (by decide) (by decide)
  have u749 : MainConjectureUpTo 749 := upTo_succ u748 (G0749.statement 749 (by norm_num) (by norm_num))
  have u750 : MainConjectureUpTo 750 := upTo_succ u749 (G0749.statement 750 (by norm_num) (by norm_num))
  have u751 : MainConjectureUpTo 751 := upTo_succ u750 (G0749.statement 751 (by norm_num) (by norm_num))
  have u752 : MainConjectureUpTo 752 := upTo_succ_nonunit u751 (by decide) (by decide)
  have u753 : MainConjectureUpTo 753 := upTo_succ_nonunit u752 (by decide) (by decide)
  have u754 : MainConjectureUpTo 754 := upTo_succ_nonunit u753 (by decide) (by decide)
  have u755 : MainConjectureUpTo 755 := upTo_succ u754 (G0755.statement 755 (by norm_num) (by norm_num))
  have u756 : MainConjectureUpTo 756 := upTo_succ u755 (G0755.statement 756 (by norm_num) (by norm_num))
  have u757 : MainConjectureUpTo 757 := upTo_succ u756 (G0755.statement 757 (by norm_num) (by norm_num))
  have u758 : MainConjectureUpTo 758 := upTo_succ_nonunit u757 (by decide) (by decide)
  have u759 : MainConjectureUpTo 759 := upTo_succ_nonunit u758 (by decide) (by decide)
  have u760 : MainConjectureUpTo 760 := upTo_succ_nonunit u759 (by decide) (by decide)
  have u761 : MainConjectureUpTo 761 := upTo_succ u760 (G0761.statement 761 (by norm_num) (by norm_num))
  have u762 : MainConjectureUpTo 762 := upTo_succ u761 (G0761.statement 762 (by norm_num) (by norm_num))
  have u763 : MainConjectureUpTo 763 := upTo_succ u762 (G0761.statement 763 (by norm_num) (by norm_num))
  have u764 : MainConjectureUpTo 764 := upTo_succ_nonunit u763 (by decide) (by decide)
  have u765 : MainConjectureUpTo 765 := upTo_succ_nonunit u764 (by decide) (by decide)
  have u766 : MainConjectureUpTo 766 := upTo_succ_nonunit u765 (by decide) (by decide)
  have u767 : MainConjectureUpTo 767 := upTo_succ u766 (G0767.statement 767 (by norm_num) (by norm_num))
  have u768 : MainConjectureUpTo 768 := upTo_succ u767 (G0767.statement 768 (by norm_num) (by norm_num))
  have u769 : MainConjectureUpTo 769 := upTo_succ u768 (G0767.statement 769 (by norm_num) (by norm_num))
  have u770 : MainConjectureUpTo 770 := upTo_succ_nonunit u769 (by decide) (by decide)
  have u771 : MainConjectureUpTo 771 := upTo_succ_nonunit u770 (by decide) (by decide)
  have u772 : MainConjectureUpTo 772 := upTo_succ_nonunit u771 (by decide) (by decide)
  have u773 : MainConjectureUpTo 773 := upTo_succ u772 (G0773.statement 773 (by norm_num) (by norm_num))
  have u774 : MainConjectureUpTo 774 := upTo_succ u773 (G0773.statement 774 (by norm_num) (by norm_num))
  have u775 : MainConjectureUpTo 775 := upTo_succ u774 (G0773.statement 775 (by norm_num) (by norm_num))
  have u776 : MainConjectureUpTo 776 := upTo_succ_nonunit u775 (by decide) (by decide)
  have u777 : MainConjectureUpTo 777 := upTo_succ_nonunit u776 (by decide) (by decide)
  have u778 : MainConjectureUpTo 778 := upTo_succ_nonunit u777 (by decide) (by decide)
  have u779 : MainConjectureUpTo 779 := upTo_succ u778 (G0779.statement 779 (by norm_num) (by norm_num))
  have u780 : MainConjectureUpTo 780 := upTo_succ u779 (G0779.statement 780 (by norm_num) (by norm_num))
  have u781 : MainConjectureUpTo 781 := upTo_succ u780 (G0779.statement 781 (by norm_num) (by norm_num))
  have u782 : MainConjectureUpTo 782 := upTo_succ_nonunit u781 (by decide) (by decide)
  have u783 : MainConjectureUpTo 783 := upTo_succ_nonunit u782 (by decide) (by decide)
  have u784 : MainConjectureUpTo 784 := upTo_succ_nonunit u783 (by decide) (by decide)
  have u785 : MainConjectureUpTo 785 := upTo_succ u784 (G0785.statement 785 (by norm_num) (by norm_num))
  have u786 : MainConjectureUpTo 786 := upTo_succ u785 (G0785.statement 786 (by norm_num) (by norm_num))
  have u787 : MainConjectureUpTo 787 := upTo_succ u786 (G0785.statement 787 (by norm_num) (by norm_num))
  have u788 : MainConjectureUpTo 788 := upTo_succ_nonunit u787 (by decide) (by decide)
  have u789 : MainConjectureUpTo 789 := upTo_succ_nonunit u788 (by decide) (by decide)
  have u790 : MainConjectureUpTo 790 := upTo_succ_nonunit u789 (by decide) (by decide)
  have u791 : MainConjectureUpTo 791 := upTo_succ u790 (G0791.statement 791 (by norm_num) (by norm_num))
  have u792 : MainConjectureUpTo 792 := upTo_succ u791 (G0791.statement 792 (by norm_num) (by norm_num))
  have u793 : MainConjectureUpTo 793 := upTo_succ u792 (G0791.statement 793 (by norm_num) (by norm_num))
  have u794 : MainConjectureUpTo 794 := upTo_succ_nonunit u793 (by decide) (by decide)
  have u795 : MainConjectureUpTo 795 := upTo_succ_nonunit u794 (by decide) (by decide)
  have u796 : MainConjectureUpTo 796 := upTo_succ_nonunit u795 (by decide) (by decide)
  have u797 : MainConjectureUpTo 797 := upTo_succ u796 (G0797.statement 797 (by norm_num) (by norm_num))
  have u798 : MainConjectureUpTo 798 := upTo_succ u797 (G0797.statement 798 (by norm_num) (by norm_num))
  have u799 : MainConjectureUpTo 799 := upTo_succ u798 (G0797.statement 799 (by norm_num) (by norm_num))
  have u800 : MainConjectureUpTo 800 := upTo_succ_nonunit u799 (by decide) (by decide)
  exact u800

end CnP
end Erdos883
