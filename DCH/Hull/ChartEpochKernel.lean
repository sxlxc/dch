module

public import DCH.Hull.ChartEpochFinish
import Mathlib.Tactic

/-! The physical calls receive legal requests. The membership test of
the functional heap therefore has a known result, and its charge is
available even when the physical implementation omits the test. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Kinetic Cslib.Algorithms.Lean
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {A : View S} {P : Stages S K}
  {hp : Parametric.Heap U.Store logBudget} {X : Index hp}

namespace Fixed

theorem updates (fixed : Fixed U A P) (same : Agreement U A X) :
    Updates X (P.engine U) where
  initial := by
    rw [same.empty]
    exact ⟨.inl ⟨rfl,rfl,rfl,rfl⟩,0,fixed.initial,by
      simp [Stages.bank,EpochUpdates.Store.empty,growthBank]⟩
  size := by
    intro a B n cr m rep linked
    obtain ⟨rfl,rfl⟩ := same.sound rep
    obtain ⟨_,x,ready,_⟩ := (same.linked ..).mp linked
    exact (fixed.size a.large (a.fits.trans a.room.le) ready).trans (P.room_bound hp a)
  insert := by
    intro a B n cr s own frame union dis rep linked p fresh arg
    obtain ⟨rfl,rfl⟩ := same.sound rep
    obtain ⟨old,x,ready,rfl⟩ := (same.linked ..).mp linked
    have no := fun eq => fresh ((U.find_ok a.data p a.large).1.mp eq)
    have room := (Nat.succ_le_succ a.fits).trans a.room
    let added := U.add a.data p a.large room fresh
    have asc : U.count added.ret=U.count a.data+1 := (U.add_ok a.data p a.large room fresh).1
    let b := EpochUpdates.finish a added.ret asc
    obtain ⟨t,mid,y,work,run,heap,away,prepared,cost,_⟩ :=
      fixed.insert (narrow s) union dis ready p a.large room fresh (narrow_argument arg)
    obtain ⟨z,after,e,k,go,storage,clean,clock,stored,price⟩ :=
      fixed.finish_runs (s:=s) (a:=a) old run heap away prepared asc
    have fees : added.time+b.time≤(hp.insert a p).time := by
      simp only [same.insert,EpochUpdates.Store.insert,dite_eq_right no,
        EpochUpdates.Store.add,added,b]
      omega
    have next : (hp.insert a p).ret=b.ret := by
      simp only [same.insert,EpochUpdates.Store.insert,dite_eq_right no]
      rfl
    refine ⟨z,after,e+P.bank b.ret.exponent b.ret.history,work+12+k,
      go.mono le_rfl (Nat.add_le_add_right (P.room_bound hp a) _),
      storage,clean,?_,P.funds a.level cost price fees,trivial⟩
    rw [next,same.linked]
    exact ⟨clock,e,stored,rfl⟩
  remove := by
    intro a B n cr s own frame union dis rep linked p live arg
    obtain ⟨rfl,rfl⟩ := same.sound rep
    obtain ⟨old,x,ready,rfl⟩ := (same.linked ..).mp linked
    have yes := (U.find_ok a.data p a.large).1.mpr live
    obtain ⟨t,after,y,work,run,heap,away,stored,cost,retire⟩ :=
      fixed.remove (narrow s) union dis ready a.history a.fits a.room p a.large live
        (narrow_argument arg)
    obtain ⟨z,go,storage,keep,clock,ports⟩ := linkedEdit_runs (s:=s) run
    have fees : (U.erase a.data p a.large live).time≤(hp.delete a p).time := by
      simp only [same.delete,EpochUpdates.Store.delete,dite_eq_left yes,
        EpochUpdates.Store.remove]
      omega
    have next : (hp.delete a p).ret=(a.remove p live).ret := by
      simp only [same.delete,EpochUpdates.Store.delete,dite_eq_left yes]
    refine ⟨z,after,y+P.bank a.exponent a.history,work,
      go.mono le_rfl (Nat.add_le_add_right (P.room_bound hp a) _),
      storage.trans heap,away,?_,P.erase_funds a.level cost fees,?_⟩
    · rw [next,same.linked]
      refine ⟨?_,y,?_,rfl⟩
      · change Boundary.Clock (counts z) a.history a.exponent
        rw [clock]
        exact old
      · change Ready A P _ _ ⟨retained (K:=K) (L:=2) z,after⟩
        rw [keep]
        exact stored
    · intro trigger
      obtain ⟨⟨ps,points,nd,seen⟩,xs,spine,uniq,all_,head⟩ := retire trigger
      exact ⟨⟨ps,by rw [ports];exact points,nd,seen⟩,xs,spine,uniq,all_,
        by rw [ports];exact head⟩

end Fixed
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
