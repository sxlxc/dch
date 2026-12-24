module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordGuard
import Mathlib.Tactic

/-! The resident predicate transports across a mark pass: only
references in the logical description, not the archived bytes, change. -/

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

variable {x : Data} {b : Bool} {a : BoundRec} {z : SiteData} {q : Line}

theorem Output.bound (o : Output h g root d l r vs top c)
    (rec_ : BoundRec.stored x h a)
    (off : Unchanged root top vs a.addr)
    (sep : ∀ q ∈ a.line, Unchanged root top vs q.addr) :
    BoundRec.stored (augment d c vs x) g (paintBound c.addr vs a) := by
  refine ⟨mem_live rec_.1,?_,?_⟩
  · rw [bound_row];exact o.unchanged off rec_.2.1
  intro line m
  obtain ⟨q,mq,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨a,b,lk,p,w⟩ := rec_.2.2 _ mq
  refine ⟨mem_live a,mem_live b,?_,hit_source p,?_⟩
  · rw [line_row];exact o.unchanged (sep _ mq) lk
  intro v mv
  obtain ⟨y,my,rfl⟩ := Option.map_eq_some_iff.mp mv
  exact hit_point (w y my)

theorem paint_keys {ks : List ℝ} {ys : List Loc}
    (p : ks.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) ys) :
    ks.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) (ys.map (paint i vs)) := by
  induction p with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih

theorem Output.resident (o : Output h g root d l r vs top c)
    (res : Resident x h b)
    (off : ∀ z ∈ x.archive b, ∀ i ∈ z.ids, Unchanged root top vs i) :
    Resident (augment d c vs x) g b := by
  have sites : (augment d c vs x).archive b = (x.archive b).map (paintSite c.addr vs) := rfl
  have refs : ((augment d c vs x).archive b).map SiteData.addr =
      (x.archive b).map SiteData.addr := by rw [sites,List.map_map];rfl
  constructor
  · intro i hi
    have lt : i < (x.archive b).length := by simpa [sites] using hi
    obtain ⟨lk,lo,hi_,closed,owners⟩ := res.rows i lt
    have sep := off _ (List.getElem_mem lt)
    dsimp only
    have at_ : ((augment d c vs x).archive b)[i] = paintSite c.addr vs (x.archive b)[i] :=
      List.getElem_map (f:=paintSite c.addr vs) (l:=x.archive b) (i:=i) (h:=hi)
    rw [refs,at_,site_row]
    refine ⟨o.unchanged (sep (x.archive b)[i].addr (by simp [SiteData.ids])) lk,
      o.bound lo (sep _ (by simp [SiteData.ids])) ?_,
      o.bound hi_ (sep _ (by simp [SiteData.ids])) ?_,closed,?_⟩
    · intro q mq
      exact sep _ (by simp [SiteData.ids,show (x.archive b)[i].lo.line = some q from mq])
    · intro q mq
      exact sep _ (by simp [SiteData.ids,show (x.archive b)[i].hi.line = some q from mq])
    intro z mz
    obtain ⟨a,ma,rfl⟩ := Option.map_eq_some_iff.mp mz
    obtain ⟨rd,l,r,s,t⟩ := owners _ ma
    exact ⟨o.unchanged (sep a.addr (by simp [SiteData.ids,ma])) rd,
      mem_live l,mem_live r,mem_live s,mem_live t⟩
  · intro z mz
    rw [sites] at mz
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
    exact paint_keys (res.keyOrder _ mw)
  intro z mz
  rw [sites] at mz
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
  obtain ⟨sub,len,tree,stored,head⟩ := res.trees _ mw
  rw [entries]
  refine ⟨sub.map _,?_,tree,?_,head⟩
  · simpa only [paintSite,List.length_map] using len
  intro i row rd
  apply o.unchanged _ (stored _ _ rd)
  have ke : i ∈ w.storage.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  exact off _ mw _ (by simp [SiteData.ids,ke])

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
