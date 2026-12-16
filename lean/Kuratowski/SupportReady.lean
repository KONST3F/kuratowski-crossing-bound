import Kuratowski.SupportBook
import Kuratowski.ZeroBook
import Kuratowski.Sew

/-! Block transfer after the native zero case and PL thin sewing. -/
namespace Kuratowski.SupportCuts
open PL

theorem weighted_of_book (M : MarkedBook) (X : Expand bookDevice) (S : Splice bookDevice)
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG:G.Loopless) :
    WeightedBound G Finset.univ :=
  book_transfer Zero.zeroBook M X S (@PL.Sew.sew) G hG Finset.univ

#print axioms weighted_of_book
end Kuratowski.SupportCuts
