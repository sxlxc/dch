module
public import DCH.Unified.Merger.DisjointCore.ScanOwners
public import DCH.Unified.Merger.DisjointCoreFront.IncidentRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

open DisjointCoreFront
variable {I : Inputs} {H : Finset Point} {u : Point → ℕ} {v : Loc}

theorem ownerEnds (graph : Graph x root h) (o : OwnerRec) (m : o ∈ owners x) : ends x o := by
  obtain ⟨z,n,e⟩ := List.mem_filterMap.mp m
  obtain ⟨b,k⟩ : ∃ b, z ∈ x.archive b :=
    (List.mem_append.mp n).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp k
  exact (((graph.resident b).rows i hi).2.2.2.2 o e).2

theorem exactSlot (a : Placement h g x.all.toFinset tab) (m : v ∈ x.all)
    (get : IncidentRec → Option ℕ) (ref : OwnerRec → Loc)
    (unique : ∀ o ∈ owners x, ∀ p ∈ owners x, ref o = ref p → o = p)
    (live : ∀ o ∈ owners x, ref o ∈ x.all)
    (update : ∀ (t : IncidentTable) o, get (t.assign o v) =
      if (t (ref o)).addr = (t v).addr then some o.addr else get (t v))
    (nil : get (tab v) = none) :
    (get ((owners x).foldl IncidentTable.assign tab v)).toFinset =
      ((owners x).toFinset.filter fun o => ref o = v).image OwnerRec.addr := by
  have step (os : List OwnerRec) (sub : os ⊆ owners x)
      (t : IncidentTable) (ids : ∀ w, (t w).addr = (tab w).addr)
      (old : ∀ o ∈ os, ref o = v → ∀ i ∈ get (t v), i = o.addr) :
      (get (os.foldl IncidentTable.assign t v)).toFinset =
        (get (t v)).toFinset ∪ (os.toFinset.filter fun o => ref o = v).image OwnerRec.addr := by
    induction os generalizing t with
    | nil => simp
    | cons o os ih =>
      have eq : get (t.assign o v) = if ref o = v then some o.addr else get (t v) := by
        rw [update,ids,ids,if_congr (show (tab (ref o)).addr = (tab v).addr ↔ ref o = v from
          ⟨a.inj _ (List.mem_toFinset.mpr (live o (sub List.mem_cons_self))) _
            (List.mem_toFinset.mpr m),fun e => by rw [e]⟩) rfl rfl]
      have more (p) (n : p ∈ os) (k : ref p = v) (i) (e : i ∈ get (t.assign o v)) : i = p.addr := by
        rw [eq] at e
        split at e
        · rename_i z
          have same := unique o (sub List.mem_cons_self) p (sub (.tail _ n)) (z.trans k.symm)
          exact (Option.some.inj e).symm.trans (congrArg _ same)
        exact old p (.tail _ n) k i e
      rw [List.foldl_cons,ih (fun _ n => sub (.tail _ n)) (t.assign o) ids more,eq,List.toFinset_cons]
      by_cases e : ref o = v
      · have le : (get (t v)).toFinset ⊆ {o.addr} := fun i n =>
          Finset.mem_singleton.mpr (old _ List.mem_cons_self e _ (Option.mem_toFinset.mp n))
        simp [e,Finset.filter_insert,Finset.union_insert]
        grind
      simp [e,Finset.filter_insert]
  simpa [nil] using step (owners x) (List.Subset.refl _) tab (fun _ => rfl) (by simp [nil])

theorem slots_exact (graph : Graph x root h) (logic : Logical x I H u)
    (a : Placement h g x.all.toFinset tab) (blank : Blank x.all.toFinset tab) (m : v ∈ x.all) :
    OwnerSlots x v ((owners x).foldl IncidentTable.assign tab v) := by
  have e := blank v (List.mem_toFinset.mpr m)
  have dst (d : Bool) (o) (n : o ∈ owners x) (p) (k : p ∈ owners x) :=
    owner_unique (d:=d) logic n k
  have src (d : Bool) (o) (n : o ∈ owners x) (p) (k : p ∈ owners x) :=
    owner_source_unique (d:=d) graph logic n k
  have ok := ownerEnds graph
  exact ⟨exactSlot a m _ _ (dst false) (fun o n => (ok o n).1) (fun _ _ => rfl) (by rw [e];rfl),
    exactSlot a m _ _ (dst true) (fun o n => (ok o n).2.1) (fun _ _ => rfl) (by rw [e];rfl),
    exactSlot a m _ _ (src false) (fun o n => (ok o n).2.2.1) (fun _ _ => rfl) (by rw [e];rfl),
    exactSlot a m _ _ (src true) (fun o n => (ok o n).2.2.2) (fun _ _ => rfl) (by rw [e];rfl)⟩

end DCH.Unified.Merger.DisjointCore.Placement
