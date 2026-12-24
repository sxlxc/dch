module
public import DCH.Unified.Merger.DisjointCore.Live
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open DisjointCoreFront
variable {x : Data} {r : ℕ} {h g : Heap} {tab : IncidentTable} {v : Loc}

/-- Pointer closure of the incident row follows from the three exact indices. -/
theorem LiveGraph.targets (b : LiveGraph x r h g tab) (v : Loc) (m : v ∈ x.all)
    (j : Fin 10) (i : ℕ) (ptr : incidentRow (tab v) j = .ptr i) : i ∈ h := by
  have plain {w : Option ℕ} (e : optPtr w = .ptr i) : w = some i := by
    cases w <;> simp [optPtr] at e ⊢;assumption
  have site (z : SiteData) (n : z ∈ x.both) (eq : i = z.addr) : i ∈ h := by
    rw [← Finmap.mem_keys,b.graph.cover,List.mem_toFinset,eq]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,n,by simp [SiteData.ids]⟩))
  have origin (d : Bool) (e : optPtr (Origins.get (tab v) d) = .ptr i) : i ∈ h := by
    obtain ⟨z,n,_,eq⟩ := (b.origins v m d i).mp (plain e)
    exact site z n eq
  have hit (k : Fin 4) (e : optPtr ((tab v).hitSites k) = .ptr i) : i ∈ h := by
    obtain ⟨d,n⟩ : ∃ d, v ∈ x.lane d :=
      (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
    have read : i ∈ (tab v).hitSites.read :=
      List.mem_filterMap.mpr ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,plain e⟩
    obtain ⟨z,p,eq,_⟩ := mem_hitList.mp ((b.hits.segment d v n).mem_iff.mp read)
    apply site z _ eq
    cases d
    · exact List.mem_append_right _ p
    exact List.mem_append_left _ p
  have owner {w : Option ℕ} {p : OwnerRec → Prop} [DecidablePred p]
      (eq : w.toFinset = ((DisjointCoreFront.owners x).toFinset.filter p).image OwnerRec.addr)
      (e : optPtr w = .ptr i) : i ∈ h := by
    have n : i ∈ w.toFinset := by simp [plain e]
    rw [eq] at n
    obtain ⟨o,l,rfl⟩ := Finset.mem_image.mp n
    obtain ⟨z,zs,oz⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp (Finset.mem_filter.mp l).1)
    obtain ⟨d,q⟩ : ∃ d, z ∈ x.archive d :=
      (List.mem_append.mp zs).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp q
    exact Finmap.mem_of_lookup_eq_some (((b.graph.resident d).rows k hk).2.2.2.2 o oz).1
  have own := b.owners v m
  fin_cases j
  · exact owner own.left ptr
  · exact owner own.right ptr
  · exact owner own.before ptr
  · exact owner own.after ptr
  · exact origin true ptr
  · exact origin false ptr
  · exact hit 0 ptr
  · exact hit 1 ptr
  · exact hit 2 ptr
  exact hit 3 ptr

end DCH.Unified.Merger.DisjointCore
