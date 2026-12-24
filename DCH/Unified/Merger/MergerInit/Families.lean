module

public import DCH.Unified.Merger.MergerInit.PairRecords
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

def cuts (I : Inputs) (side : Bool) :=
  (Init.batch (source I (!side)) (initialBands I side)).result.2

def CutRows (h : Rows 10) (w : Word) (xs : List SymShortcut) :=
  ∃ ids, SymShortcutList h w xs ids

theorem CutRows.mono {h k : Rows 10} {w xs} (a : CutRows h w xs) (inc : HeapSub h k) :
    CutRows k w xs := by
  obtain ⟨ids,e,rows⟩ := a
  exact ⟨ids,e,rows.mono inc inc⟩

namespace Family
open Renew

def slots : Slots Size := [(hi cut,2),(lo cut,2)]

def routine : Routine Size 10 := .seq (lo v0) (rRead (lo v0) 1 (lo v0))
  (.seq (hi v0) (rRead (hi v0) 2 (hi v0)) Init.pair)

def Geometry (I : Inputs) :=
  ∀ᶠ t in levels, Init.Realization I (initialBands I false) (initialBands I true) t

theorem listHeap {t : Renew.Machine} {w base l} (a : Installed t w base ∅ l) :
    Selection.ListHeap 2 l (t.reg cOutFresh) ∧ CutRows t.heap (t.reg cOutFresh) w.result.2 := by
  obtain ⟨xs,k,n,_,_,e,c⟩ := a.shortcuts
  exact ⟨⟨xs,k,n,e.1.symm ▸ cutSpine c⟩,xs,e⟩

theorem routine_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (s : Bank) (leg : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base s.heap)
    (x : s.reg (lo v0) = .ptr root) (y : s.reg (hi v0) = .ptr root)
    (left : Gaps.Records s.heap (s.reg (lo b0)) (initialBands I false))
    (right : Gaps.Records s.heap (s.reg (hi b0)) (initialBands I true)) :
    let n := 1+I.left.length+I.right.length
    ∃ t, routine.Runs s t ((82*localRate+13)*n) (s.size+320*n) ∧
      Piles s.heap t.heap (heads t.reg slots) ∧
      CutRows t.heap (t.reg (lo cut)) (cuts I false) ∧
      CutRows t.heap (t.reg (hi cut)) (cuts I true) ∧ Geometry I := by
  obtain ⟨h,lk,ea,we⟩ := src.cursors inc
  let a := s.put (lo v0) (h 1)
  let b := a.put (hi v0) (h 2)
  have ne : hi v0 ≠ lo v0 := by
    intro e;have z := congrArg Fin.val e
    change Renew.Regs + 0 = 0 at z
    have pos : 0 < Renew.Regs := (v0.isLt : 0 < _)
    omega
  have r₁ := rRead_runs s (lo v0) 1 (lo v0) x lk
  have r₂ := rRead_runs a (hi v0) 2 (hi v0) (a:=root) (by simp [a,Store.put,ne,y]) lk
  obtain ⟨p,q,eq,pv,pb,qv,qb⟩ := unpack_pair b
  have saved (i : Fin Size) (n₁ : i ≠ lo v0) (n₂ : i ≠ hi v0) : b.reg i = s.reg i := by
    simp [b,a,Store.put,n₁,n₂]
  have cross (i j : Fin Renew.Regs) : lo i ≠ hi j := by
    intro e;have z := congrArg Fin.val e
    change i.val = Renew.Regs+j.val at z;omega
  have bw : b.reg (lo b0) = s.reg (lo b0) := saved _ (by decide) (cross _ _)
  have be : b.reg (hi b0) = s.reg (hi b0) := saved _ (cross _ _).symm (fun e => (show b0 ≠ v0 by decide) ((Banks.right _ _).injective e))
  obtain ⟨lcol,lm⟩ := initialBands_spec leg false
  obtain ⟨rcol,rm⟩ := initialBands_spec leg true
  have first : Init.Input p b.heap I.points (east I) (initialBands I false) :=
    ⟨by rw [pv];simpa [b,a,Store.put,ne.symm] using ea,by rw [pb,bw];exact left,source_pool I true,lcol⟩
  have other : Init.Input q b.heap I.points (west I) (initialBands I true) :=
    ⟨by rw [qv];simpa [b,a,Store.put] using we,by rw [qb,be];exact right,source_pool I false,rcol⟩
  obtain ⟨i,j,k,i',j',k',u,v,l,r,go,li,ri,heap,dis,apart,_,more,geom⟩ :=
    Init.families_runs leg first other (lm.and rm)
  rw [eq] at go
  obtain ⟨lp,lc⟩ := listHeap li
  obtain ⟨rp,rc⟩ := listHeap ri
  have block : Piles b.heap v.heap [(v.reg cOutFresh,2),(u.reg cOutFresh,2)] := by
    rw [heap,rows_union_assoc]
    rw [rows_disjoint_union_left] at apart
    exact .cons (rows_disjoint_union_right.mpr ⟨dis,apart.1⟩) rp (.cons apart.2 lp .nil)
  have sz : b.heap.keys.card = s.size := rfl
  have sa : a.size = s.size := rfl
  refine ⟨_,(Routine.seq_runs (lo v0) r₁ (Routine.seq_runs (hi v0) r₂ go)).mono
    (by rw [Nat.add_mul (82*localRate),Nat.add_mul (82*localRate) 13];omega)
    (by omega),?_,?_,?_,geom⟩
  · simp only [heads,slots,List.map_cons,List.map_nil,hi,lo,Banks.left_reg,Banks.right_reg,stop_cut]
    exact block
  · rw [lo,Banks.left_reg,stop_cut];exact lc.mono more
  rw [hi,Banks.right_reg,stop_cut];exact rc
end Family

end DCH.Unified.Merger.MergerInit
