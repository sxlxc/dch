module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseUnmodified
import Mathlib.Tactic

/-! An exact account of the post-sweep pin read at every cache. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open AdjacentRun
open SpineCore (Enabled)
variable {dst : Data} {us : List Loc} {job : Job}
  {tab : IncidentTable} {h' g' : Heap}


theorem cache_unique (st : Chord.State x root h) (m : v ∈ x.all) (n : a ∈ x.all)
    (eq : v.cache = a.cache) : v = a := by
  have back (u : Loc) (mu : u ∈ x.all) : ∃ row, h.lookup u.cache = some row ∧ row 6 = .ptr u.addr := by
    rcases List.mem_append.mp mu with p|p <;> exact (cache st p).1
  obtain ⟨_,p,i⟩ := back v m
  obtain ⟨_,q,j⟩ := back a n
  rw [eq] at p
  cases Option.some.inj (p.symm.trans q)
  have tag := Word.ptr.inj (i.symm.trans j)
  have nd : (x.all.map Loc.addr).Nodup := by
    have all_ := (List.nodup_cons.mp st.unique).2
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp all_).1).1).1).1
  exact List.inj_on_of_nodup_map nd m n tag

def written (job : Job) (us : List Loc) (v : Loc) (w : Word) : Word :=
  if v ∈ anchors us then .ptr (claim job v) else if v ∈ us then .nil else w

theorem AdjacentRun.Processed.written (p : Processed x (rinse h us) root d us dst g t gone)
    (st : Chord.State x root h) (inc : us ⊆ x.lane d)
    (mv : v ∈ x.all) (lk : h.lookup v.cache = some row) :
    ∃ w, (repinned job us g).lookup v.cache = some w ∧ w 8 = Fuse.written job us v (row 8) := by
  have off : v.cache ∉ root :: (x.cuts d).flatMap Cut.ids := by
    rcases List.mem_append.mp mv with q|q <;> exact (off_addr st q).2.1

  have field : FixedField root (x.cuts d) us v.cache 8 :=
    ⟨fun m => off (List.mem_cons_of_mem _ m),fun _ => by decide,fun _ => by decide⟩
  obtain ⟨_,prev,_,key⟩ := rinse_read (vs:=us) lk
  obtain ⟨_,now,old⟩ := p.unmodified field _ prev
  have unique (u) (mu : u ∈ us) (eq : u.cache = v.cache) : u = v :=
    cache_unique st (mem_all (inc mu)) mv eq
  unfold Fuse.written repinned
  split
  next hit => exact putPins_hit now hit (fun _ m => unique _ (anchors_subset m))
  next miss =>
    have inv : v.cache ∈ us.map Loc.cache ↔ v ∈ us := by
      constructor
      · intro m
        obtain ⟨u,n,eq⟩ := List.mem_map.mp m
        exact unique _ n eq ▸ n
      exact List.mem_map_of_mem
    have rest : v.cache ∉ (anchors us).map Loc.cache := by
      intro m
      obtain ⟨u,n,eq⟩ := List.mem_map.mp m
      exact miss (unique _ (anchors_subset n) eq ▸ n)
    rw [putPins_off rest]
    simp only [inv] at key
    exact ⟨_,now,old.trans key⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
