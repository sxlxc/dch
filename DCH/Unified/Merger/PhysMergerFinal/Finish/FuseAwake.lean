module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetOutside
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Input
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000

open Chord AdjacentRun
variable {I : Params → Inputs} {root ticks : ℕ} {h g k : Heap} {x dst : Data}
  {d : Bool} {c : Cut} {t : Mem} {cs gone : List Cut} {vs pre tail us : List Loc}
  {js : List Job} {j : Job}


open SpineCore Selective
variable {τ : Params} {L R : Loc} {v u : Loc} {a b : Columns}
  {z : SiteData} {ss : List SiteData}

/-! Within a renewed interval every enabled locator is either unmarked
or the first locator of one of the removed cuts. -/

private theorem minimum_owner (st : Chord.State x root h)
    (ord : (x.lane d).Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1))
    (run : ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (L.eval τ).1 (R.eval τ).1)
    (mu : u ∈ x.lane d) (mv : v ∈ x.lane d)
    (own : u.shortcut = some c.addr) (hit : v.shortcut = some c.addr)
    (en : Enabled x v) : (v.eval τ).1 ≤ (u.eval τ).1 := by
  by_contra! low
  obtain ⟨a,pair,ne⟩ := en.resolve_left (by simp [hit])
  have side : v.side = d := by
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mv
    exact ((st.lanes d).cells i lt).1
  rw [side] at pair
  have ma := pair.mem.1
  have early := ((run u mu).mp own).1
  obtain ⟨pre,tail,eq⟩ := pair
  rw [eq] at ord mu
  obtain ⟨_,main,before⟩ := List.pairwise_append.mp ord
  have av := (List.pairwise_cons.mp main).1 v List.mem_cons_self
  have ua : (u.eval τ).1 ≤ (a.eval τ).1 := by
    rcases List.mem_append.mp mu with pre|rest
    · exact (before _ pre _ List.mem_cons_self).le
    rcases List.mem_cons.mp rest with rfl|rest
    · rfl
    rcases List.mem_cons.mp rest with rfl|after_
    · exact (lt_irrefl _ low).elim
    exact (low.not_ge (((List.pairwise_cons.mp main.tail).1 _ after_).le)).elim
  exact ne (((run a ma).mpr
    ⟨early.trans_le ua,av.trans ((run v mv).mp hit).2⟩).trans hit.symm)

private theorem one_enabled (st : Chord.State x root h)
    (mu : u ∈ x.lane d) (mv : v ∈ x.lane d)
    (eu : Enabled x u) (ev : Enabled x v) (tag : u.shortcut ≠ none)
    (eq : u.shortcut = v.shortcut) : u = v := by
  obtain ⟨i,e⟩ := Option.ne_none_iff_exists'.mp tag
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (st.marks d _ mu _ e)
  obtain ⟨l,r,br,_⟩ := st.guards d c mc
  obtain ⟨τ,ord,run⟩ := br.run.exists
  have nd : ((x.lane d).map (fun v => (v.eval τ).1)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact ord.imp fun h => h.ne
  exact List.inj_on_of_nodup_map nd mu mv (le_antisymm
    (minimum_owner st ord run mv mu (eq.symm.trans e) e eu)
    (minimum_owner st ord run mu mv e (eq.symm.trans e) ev))

def awake (x : Data) (us : List Loc) :=
  (us.filter fun v => decide (Enabled x v)).length

private theorem awake_split (x : Data) (vs : List Loc) :
    awake x vs = (visibleInside vs).length +
      (vs.filter fun v => decide (Enabled x v ∧ v.shortcut ≠ none)).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v.shortcut = none
    · have e : Enabled x v := .inl h
      simp [awake,visibleInside,h,e] at ih ⊢
      omega
    by_cases e : Enabled x v <;> simp [awake,visibleInside,h,e] at ih ⊢ <;> omega

theorem Frame.awake_bound (fr : Frame x h root d vs gone cs g)
    (lane : x.lane d = pre ++ vs ++ tail) :
    awake x vs ≤ (visibleInside vs).length + gone.length := by
  rw [awake_split]
  apply Nat.add_le_add_left
  let marked := vs.filter fun v => decide (Enabled x v ∧ v.shortcut ≠ none)
  have marks (u) (m : u ∈ marked) : u ∈ vs ∧ Enabled x u ∧ u.shortcut ≠ none := by
    simpa [marked] using m
  have inc : vs ⊆ x.lane d := fun _ m => by simp [lane,m]
  have unique : vs.Nodup := by
    have keep := (fr.state.lanes d).unique.of_map
    rw [lane,List.nodup_append,List.nodup_append] at keep
    exact keep.1.2.1
  have nd : (marked.map Loc.shortcut).Nodup := by
    refine (unique.sublist List.filter_sublist).map_on ?_
    intro u mu v mv
    obtain ⟨m,e,n⟩ := marks u mu
    obtain ⟨l,r,_⟩ := marks v mv
    exact one_enabled fr.state (inc m) (inc l) e r n
  have sub : marked.map Loc.shortcut ⊆ (gone.map Cut.addr).map some := by
    intro i mi
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mi
    obtain ⟨m,_,tag⟩ := marks u mu
    obtain ⟨w,e⟩ := Option.ne_none_iff_exists'.mp tag
    rw [e]
    exact List.mem_map_of_mem (fr.covered _ m _ e)
  simpa only [List.length_map] using nd.length_le_of_subset sub

theorem still_enabled {lab : Relabeled x dst}
    (st : Chord.State x root h) (lane : x.lane d = pre ++ vs ++ tail)
    (fixed : RepairedMarks x dst vs lab) (mv : v ∈ x.all)
    (off : v ∉ vs) (active : Enabled x v) :
    Enabled dst (Relabel.loc lab.tags v) := by
  have same := fixed.kept _ mv off
  by_cases tag : v.shortcut = none
  · exact .inl (same.trans tag)
  obtain ⟨w,pair,ne⟩ := active.resolve_left tag
  have mw := pair.mem.1
  obtain ⟨xs,ys,eq⟩ := pair
  refine .inr ⟨Relabel.loc lab.tags w,⟨xs.map (Relabel.loc lab.tags),ys.map (Relabel.loc lab.tags),?_⟩,?_⟩
  · change dst.lane v.side = _
    rw [lab.lane,eq,List.map_append,List.map_cons,List.map_cons]
  rw [same]
  by_cases inside : w ∈ vs
  · have inc : vs ⊆ x.lane d := fun _ m => by simp [lane,m]
    have side := (st.mem_marked mw inc (List.mem_map_of_mem inside)).2
    rw [side] at eq
    rw [fixed.last _ (last_of_predecessor st lane eq inside off)]
    exact Ne.symm tag
  rw [fixed.kept _ (mem_all mw) inside]
  exact ne

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
