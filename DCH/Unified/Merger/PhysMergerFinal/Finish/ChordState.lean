module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordClearance
import Mathlib.Tactic

/-! A compositional insertion theorem on a heap which may also contain
the incidence index, the directory, bridge boxes and caller state. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {x : Data} {b : Bool} {u : Cut} {z : SiteData} {pre tail : List Loc}

structure State (x : Data) (root : ℕ) (h : Heap) : Prop where
  unique : (x.ids root).Nodup
  live : ∀ i ∈ x.ids root, i ∈ h
  heads : ∀ b, ∃ row, h.lookup root = some row ∧ row (cutHeadField b) = optPtr (first x b)
  lanes : ∀ b, SpineFront.FullLanes h b (x.lane b)
  order : ∀ b, ordered (x.lane b)
  guards : SpineFront.GuardRows x h
  marks : ∀ b, ∀ v ∈ x.lane b, ∀ i, v.shortcut = some i → i ∈ (x.cuts b).map Cut.addr

theorem State.live_first (a : State x root h) (d) : Live h (first x d) :=
  fun _ eq => Finmap.mem_keys.mpr (a.live _ (cut_id (first_id eq)))

theorem State.live_mark (a : State x root h) (m : v ∈ x.lane b)
    (eq : v.shortcut = some i) : i ∈ h := by
  obtain ⟨_,p,rfl⟩ := List.mem_map.mp (a.marks b v m i eq)
  exact a.live _ (cut_id ((Cut.addr_sub _).subset (List.mem_map_of_mem (mem_pool p))))

theorem State.mem_marked (a : State x root h) (m : v ∈ x.lane b)
    (inc : vs ⊆ x.lane d) (mi : v.addr ∈ vs.map Loc.addr) : v ∈ vs ∧ b = d := by
  have nd : (x.all.map Loc.addr).Nodup := by
    have all_ := (List.nodup_cons.mp a.unique).2
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp all_).1).1).1).1
  obtain ⟨w,mw,e⟩ := List.mem_map.mp mi
  have eq : w = v := List.inj_on_of_nodup_map nd (mem_all (inc mw)) (mem_all m) e
  subst w
  have side {b} (p : v ∈ x.lane b) : v.side = b := by
    obtain ⟨_,lt,rfl⟩ := List.mem_iff_getElem.mp p
    exact ((a.lanes b).cells _ lt).1
  exact ⟨mw,(side m).symm.trans (side (inc mw))⟩

theorem Output.head (o : Output h g root d l r vs (first x d) c)
    (a : State x root h) (inc : vs ⊆ x.lane d) (b) :
    ∃ row, g.lookup root = some row ∧ row (cutHeadField b) = optPtr (first (augment d c vs x) b) := by
  obtain ⟨_,lk,k⟩ := a.heads b
  obtain ⟨_,rd,fields⟩ := o.old lk
  have off : root ∉ vs.map Loc.addr := by
    intro m
    obtain ⟨_,mv,eq⟩ := List.mem_map.mp m
    exact (first_clear a.unique d d _ (inc mv)).1 eq.symm
  refine ⟨_,rd,?_⟩
  have cuts : ((x.cuts b).map (paintCut c.addr vs)).map Cut.addr = (x.cuts b).map Cut.addr := by
    rw [List.map_map];rfl
  rw [fields,k]
  by_cases e : d = b
  · subst b
    simp [first,augment,optPtr]
  have ne : cutHeadField b ≠ cutHeadField d := by
    cases b <;> cases d <;> first | contradiction | decide
  rw [ite_eq_right (by simp [first_away a.unique d,ne,off])]
  simp only [first,augment,ite_eq_right e,List.nil_append,cuts]

theorem Output.state (o : Output h g root d l r vs (first x d) c)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail)
    (vacant : ∀ v ∈ vs, v.shortcut = none)
    (born : Bracket (span pre l (vs.map (recolor c.addr)) r tail) c l r) :
    State (augment d c vs x) root g ∧
      ∀ b, Resident x h b → Resident (augment d c vs x) g b := by
  have inc : vs ⊆ x.lane d := by intro v m;simp [lane,span,m]
  have sub : vs ⊆ x.all := fun _ m => mem_all (inc m)
  have clear : ∀ b, ∀ v ∈ x.lane b, v.addr ∈ vs.map Loc.addr → v.shortcut = none :=
    fun _ v m z => vacant _ (a.mem_marked m inc z).1
  obtain ⟨nd,keys⟩ := o.ids a.unique a.live
  refine ⟨⟨nd,keys,o.head a inc,fun b => o.lanes (a.lanes b) (first_clear a.unique _ _),?_,
    o.guards a.guards (fun _ _ m =>
      ⟨first_copy a.unique m (by simp) sub,first_copy a.unique m (by simp) sub⟩)
      clear lane (a.lanes d).unique born,?_⟩,
    fun _ r => o.resident r (fun _ m _ p => first_site a.unique m p sub)⟩
  · intro b
    filter_upwards [a.order b] with τ ord
    exact List.pairwise_map.mpr ord
  intro b v mv i eq
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  change (if w.addr ∈ vs.map Loc.addr then some c.addr else w.shortcut) = some i at eq
  split at eq
  next yes =>
    have e := (a.mem_marked mw inc yes).2
    subst b
    cases Option.some.inj eq
    simp [augment]
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp (a.marks b _ mw _ eq)
  exact List.mem_map.mpr ⟨_,mem_cut m,rfl⟩

theorem insert_runs (a : State x root s.heap) (lane : x.lane d = span pre l vs r tail)
    (nonempty : vs ≠ []) (vacant : ∀ v ∈ vs, v.shortcut = none)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (install d).Runs s t (5*vs.length+58) (s.size+3) ∧
      Output s.heap t.heap root d l r vs (first x d) c ∧
      State (augment d c vs x) root t.heap ∧
      (∀ b, Resident x s.heap b → Resident (augment d c vs x) t.heap b) ∧
      t.reg 9 = .ptr c.addr ∧ t.reg 0 = .ptr r.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  have w := Window.of_lane (lane ▸ a.lanes d) nonempty (a.heads d) (a.live_first d)
  obtain ⟨_,_,run,out,head,left,right,hdr,br,_⟩ :=
    birth w (lane ▸ a.order d) (fun _ m _ eq => a.live_mark (lane.symm ▸ m) eq) lo hi tag
  obtain ⟨state,res⟩ := out.state a lane vacant br
  exact ⟨_,_,run,out,state,res,head,left,right,hdr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
