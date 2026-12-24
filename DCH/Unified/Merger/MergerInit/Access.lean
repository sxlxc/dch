module

public import DCH.Unified.Merger.MergerInit.Stage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

/-- Linked inputs and outputs at one directional directory entry. -/
def Linked (h : Rows 10) (v b g k : Word) (V : List TaggedPoint) (bs : List Gaps.Band) :=
  let result := (Init.batch V bs).result
  Renew.Cursor h v V ∧ Gaps.Records h b bs ∧
  ∃ gs ks, SymGuardList h g result.1 gs ∧ SymShortcutList h k result.2 ks

def Families (I : Inputs) (root : ℕ) (h : Rows 10) :=
  ∃ row bs cs, h.lookup root = some row ∧
    Linked h (row 1) (row 3) (row 4) (row 5) (east I) bs ∧
    Linked h (row 2) (row 6) (row 7) (row 8) (west I) cs ∧
    ∀ᶠ t in levels, Init.Realization I bs cs t

private theorem cursors {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {base g : Rows 10} {old : Row} (h : Row) (src : Sources d root I loc base)
    (lk : base.lookup root = some old) :
    let r := Init.set old h
    let o := (base ∪ g).insert root r
    Renew.Cursor o (r 1) (east I) ∧ Renew.Cursor o (r 2) (west I) := by
  obtain ⟨dir,core,l,r,xs,ys,x,y,_,left,right,wx,ey,dis,_,fresh,rfl⟩ := src.parts
  rw [Finmap.lookup_insert] at lk
  obtain rfl := Option.some.inj lk
  intro header owned
  have both : Seed.Contains (r ∪ l) owned := by
    intro i v rd
    have m := Finmap.mem_of_lookup_eq_some rd
    have n : i ≠ root := fun e => fresh (e ▸ Finmap.mem_union.mpr (.inl m))
    have mem : i ∈ r ∪ l ∪ core := Finmap.mem_union.mpr (.inl m)
    unfold owned
    rw [Finmap.lookup_insert_of_ne _ n,Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr mem)),
      Finmap.lookup_insert_of_ne _ n,Finmap.lookup_union_left m,rd]
  constructor
  · rw [← ey,show header 1 = y by simp [header,Init.set,directoryRow]]
    exact right.cursor fun i v rd => both i v
      ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd)
  rw [← wx,show header 2 = x by simp [header,Init.set,directoryRow]]
  exact left.cursor fun i v rd => both i v (under dis rd)

theorem FullMergerState.linked {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned : Rows 10} (a : FullMergerState d root I loc owned) :
    Families I root owned ∧ ∀ side, Native.Selections owned I side := by
  obtain ⟨base,g,old,h,src,sep,lk,_,eq,rd,data⟩ := a.published
  have inc : HeapSub g owned := by
    intro i r l
    have n : i ≠ root := fun e => sep _ (Finmap.mem_of_lookup_eq_some lk)
      (e ▸ Finmap.mem_of_lookup_eq_some l)
    rw [eq,Finmap.lookup_insert_of_ne _ n];exact under sep l
  have c := cursors (g:=g) h src lk
  dsimp only at c
  rw [← eq] at c
  obtain ⟨ids,x⟩ := data.westCuts.mono inc
  obtain ⟨ads,y⟩ := data.eastCuts.mono inc
  exact ⟨⟨_,initialBands I false,initialBands I true,rd,
    ⟨c.1,data.west.mono inc,[],ids,⟨data.empty.1,trivial⟩,x⟩,
    ⟨c.2,data.east.mono inc,[],ads,⟨data.empty.2,trivial⟩,y⟩,a.geometry⟩,
    fun side => (data.selected side).mono inc⟩

theorem FullMergerState.initialReal_spec {d : Directory} {root : ℕ} {I : Inputs}
    {loc : LocatorTable} {owned : Rows 10} (a : FullMergerState d root I loc owned) (side : Bool) :
    ∀ᶠ t in levels, let J := evaluated t I
      ∃ b, (initialReal (J.side side) (J.side (!side))).1 = some b ∧
        b.bands = realBands (J.side side) (J.side (!side)) ∧
        List.Forall₂ (Agrees I.points t) (Packed.selected I side) b.selections := by
  filter_upwards [a.directions side] with t spec
  obtain ⟨v,ev,sel⟩ := spec.2.2
  intro J
  have eq := Prod.ext ev (rfl : (initializeSelected (J.side side) (J.side (!side))).2 = _)
    (y:=(some v,(initializeSelected (J.side side) (J.side (!side))).2))
  rw [initialReal,eq]
  exact ⟨_,rfl,rfl,sel⟩

end DCH.Unified.Merger.MergerInit
