module

public import DCH.Merger.ReestablishJoinTrace
import Mathlib.Tactic

/-! Run the joined splitter on the exact joined descriptor. Rank the pivot
by the left inclusive size, read its candidate record, and shoot from
the adjacent cursors obtained by splitting the scanned outer chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "C" => PointCertificate T S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T (discretize S K)
variable {xs : List ℝ} {closed : SplitterJoin.Closed xs} {p q : PointCertificate T S K}
  {read : ℝ→SiteInput T} {full : Slice (SiteInput T)}

open Reestablish

theorem SiteInput.unique {a b : SiteInput T} (same : a.p=b.p) : a=b := by
  obtain ⟨p,r⟩ := a
  obtain ⟨q,s⟩ := b
  change p=q at same
  subst q
  obtain ⟨l,h⟩ := r.directions_unique s
  cases r
  cases s
  dsimp only at l h
  subst_vars
  rfl

inductive JoinExecution (closed : SplitterJoin.Closed xs) (p q : C)
    (read : ℝ→SiteInput T) (tab : CandidateTable T) (full : Slice (SiteInput T)) :
    AlignedArray (UpperChain D) p.origin.1 q.origin.1 → HeldSites tab (.selected p) (.selected q) → ℕ → ℕ → Prop
  | pause (array : AlignedArray (UpperChain D) p.origin.1 q.origin.1) (a : JoinQuery closed p q read) (later : Closed ℝ xs)
      (said : a.answer=.pause later) (s : GapState read p q)
      (cols : s.keys=xs) (stored : HEq s.splitter later) (sep : p.right.1<q.left.1)
      (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame tab p.origin q.origin full)
      (keys : s.keys=full.items.map (fun u => u.p.1)) :
      JoinExecution closed p q read tab full array (.step (.joined p q read s sep full rows frame keys) (.done _)) a.work (a.work+16)
  | split (array : AlignedArray (UpperChain D) p.origin.1 q.origin.1) (a : JoinQuery closed p q read) (l : Open ℝ) (x : ℝ) (r : Open ℝ)
      (said : a.answer=.split l x r) (v : C) (i : ℕ) (inside : i<full.size)
      (org : v.origin=(read x).p) (sel : (full.get i inside).p=v.origin)
      (rankL : l.ends.size=i+1) (rankR : r.ends.size=full.size-i)
      (sepL : p.right.1<v.left.1) (sepR : v.right.1<q.left.1)
      (left : JoinedArm tab p v (full.left (i+1) inside)) (right : JoinedArm tab v q (full.right (i+1) inside))
      (head : HeldSites tab (.selected p) (.selected v)) (tail : HeldSites tab (.selected v) (.selected q))
      (one : KeptPayloads tab left.bands head) (two : KeptPayloads tab right.bands tail)
      (pos : v.origin.1∈Icc p.origin.1 q.origin.1) (m n : ℕ)
      (hitL : (shootArray ((full.get i inside).probe false) ((array.split (upperChain_increasing D) v.origin.1 pos).left.cursor true)).point=some v.left)
      (hitR : (shootArray ((full.get i inside).probe true) ((array.split (upperChain_increasing D) v.origin.1 pos).right.cursor false)).point=some v.right)
      (first : RefineOrdinary D (.selected p) (.selected v) (.fresh (full.left (i+1) inside))
        (array.split (upperChain_increasing D) v.origin.1 pos).left left.bands m)
      (last : RefineOrdinary D (.selected v) (.selected q) (.fresh (full.right (i+1) inside))
        (array.split (upperChain_increasing D) v.origin.1 pos).right right.bands n) :
      JoinExecution closed p q read tab full array (head.append tail) (a.work+left.work+right.work)
        (a.work+(array.split (upperChain_increasing D) v.origin.1 pos).work+
        (shootArray ((full.get i inside).probe false) ((array.split (upperChain_increasing D) v.origin.1 pos).left.cursor true)).tests+
        (shootArray ((full.get i inside).probe true) ((array.split (upperChain_increasing D) v.origin.1 pos).right.cursor false)).tests+m+n+36)

theorem JoinTrace.execute {ready : HeldSites tab (.selected p) (.selected q)} {work : ℕ}
    {es : List Ev} (ran : JoinTrace closed p q read tab full ready work es)
    (valid : EventList W (.selected p) (.selected q) es)
    (array : AlignedArray (UpperChain D) p.origin.1 q.origin.1) :
    ∃time, JoinExecution closed p q read tab full array ready work time ∧
      time≤work+(es.map (PhaseEvent.work W)).sum+65*es.length+16+array.credit := by
  cases ran with
  | pause a later said s cols stored sep rows frame keys =>
    exact ⟨_,.pause array a later said s cols stored sep rows frame keys,by omega⟩
  | split a l x r said v i inside org sel rankL rankR sepL sepR left right head tail one two =>
    have pos : v.origin.1∈Icc p.origin.1 q.origin.1 :=
      ⟨p.origin_mem.2.trans (sepL.le.trans v.origin_mem.1),v.origin_mem.2.trans (sepR.le.trans q.origin_mem.1)⟩
    let cut := array.split (upperChain_increasing D) v.origin.1 pos
    have good := valid.realized _ (List.mem_append_right _ List.mem_cons_self)
    have same : full.get i inside=read x := SiteInput.unique (sel.trans org)
    obtain ⟨hl,hr,paid⟩ := shoot_pair (p:=.selected p) (q:=.selected q) array (read x) v good pos
    obtain ⟨m,first,bill₁⟩ := refine_ordinary left.produced.output
      (Reestablish.KeptPayloads.ordinary one) left.geometry.realized cut.left
    obtain ⟨n,last,bill₂⟩ := refine_ordinary right.produced.output
      (Reestablish.KeptPayloads.ordinary two) right.geometry.realized cut.right
    refine ⟨_,.split array a l x r said v i inside org sel rankL rankR sepL sepR
      left right head tail one two pos m n (same ▸ hl) (same ▸ hr) first last,?_⟩
    have credit := array.cut_cost (upperChain_increasing D) pos
    dsimp only [cut,SiteEnd.point] at credit paid bill₁ bill₂ ⊢
    simp only [same,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,List.length_cons]
    omega

end DCH.Merger
