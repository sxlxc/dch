module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBook
import Mathlib.Tactic

/-! Joining the edited and mixed lists in two banks, with an optional stationary archive. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

variable {ls le lm rs re rm : List SiteData}

abbrev Pair := Fin 8 → Word
def values (xs ys : List SiteData) : Pair :=
  ![beginAt xs,endAt xs,beginAt ys,endAt ys,.nil,.nil,.nil,.nil]

def connect : Routine (8+8) 10 := Banks.join (knot 0 1) (knot 7 8) 4

def plugs (le re lm rm : List SiteData) (h : Heap) :=
  Banks.store (values le re) (values lm rm) h

structure Wired (h : Heap) (t : Store (8+8) 10) (xs ys zs : List SiteData) : Prop
    extends Joined h t.heap xs ys zs where
  eFirst : t.reg (Fin.castAdd 8 (0 : Fin 8)) = beginAt ys
  eLast : t.reg (Fin.castAdd 8 (3 : Fin 8)) = endAt ys
  mixFirst : t.reg (Banks.right 8 8 0) = beginAt zs
  mixLast : t.reg (Banks.right 8 8 3) = endAt zs

theorem connect_runs (left : Book h ls le lm) (right : Book h rs re rm) (empty : ls = [] ∨ rs = [])
    (nd : (((ls ++ rs) ++ (le ++ re)).flatMap SiteData.ids).Nodup) :
    ∃ t, connect.Runs (plugs le re lm rm h) t 11 h.keys.card ∧
      Wired h t (ls ++ rs) (le ++ re) (lm ++ rm) := by
  have addr := (headers _).nodup nd
  have edit : ((le ++ re).map SiteData.addr).Nodup := by
    rw [List.map_append] at addr
    exact (List.nodup_append.mp addr).2.1
  have mix := ((joined_perm left right).map SiteData.addr).nodup_iff.mpr addr
  obtain ⟨t,go,d⟩ := knot_runs (s:=⟨values le re,h⟩) left.edit right.edit rfl rfl rfl rfl rfl
    (by decide) edit

  obtain ⟨u,go',e⟩ := knot_runs (s:=⟨values lm rm,t.heap⟩)
    (d.touch.chain left.spine (by decide) (by decide) (by decide) (by decide))
    (d.touch.chain right.spine (by decide) (by decide) (by decide) (by decide))
    rfl rfl rfl rfl rfl (by decide) mix
  have k := Banks.runs (b:=values lm rm) 4 go go'
  refine ⟨_,k.mono le_rfl (max_le le_rfl go.output_size),
    stitch left right empty nd d.touch d.line e.touch e.line,
    (Banks.left_reg ..).trans d.head,(Banks.left_reg ..).trans d.tail,
    (Banks.right_reg ..).trans e.head,(Banks.right_reg ..).trans e.tail⟩

theorem Book.middle (perm : zs.Perm (xs ++ ys)) (sites : ∀ z ∈ xs ++ ys, LinkedSite h z)
    (left : Normal.Predecessors h .nil (xs.map SiteData.addr))
    (right : Normal.Predecessors h .nil (ys.map SiteData.addr))
    (l : ArchivePath.Walk h 1 (xs.map SiteData.addr))
    (r : ArchivePath.Walk h 1 (ys.map SiteData.addr))
    (seq : Links h zs) : Book h xs ys zs := by
  have chain (as : List SiteData) (pred : Normal.Predecessors h .nil (as.map SiteData.addr))
      (next : ArchivePath.Walk h 1 (as.map SiteData.addr)) : Chain h 0 1 as := by
    intro pre z post eq
    subst as
    rw [List.map_append,List.map_cons] at pred next
    obtain ⟨row,lk,head⟩ := next.head
    have prev (p : Word) (us : List ℕ)
        (old : Normal.Predecessors h p (us ++ z.addr :: post.map SiteData.addr)) :
        row 0 = ((us.getLast?.map Word.ptr).getD p) := by

      induction us generalizing p with
      | nil =>
        obtain ⟨v,read,hv⟩ := old.1
        exact (congrFun (Option.some.inj (lk.symm.trans read)) _).trans hv
      | cons u us ih =>
        have t := ih (.ptr u) old.2
        cases us <;> simpa [List.getLast?_cons] using t
    refine ⟨_,lk,?_,head.trans (by cases post <;> rfl)⟩
    rw [prev _ _ pred,List.getLast?_map]
    unfold endAt
    cases pre.getLast? <;> rfl
  exact ⟨perm,sites,chain xs left l,chain ys right r,seq⟩

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
