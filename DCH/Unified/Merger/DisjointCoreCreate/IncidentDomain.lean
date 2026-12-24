module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentMap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

def points (z : SiteData) := z.lo.vertex :: z.hi.vertex :: z.inner

theorem member (m : (i,a) ∈ batch ss) : ∃ z ∈ ss, a = z.addr ∧ ∃ v ∈ points z, i = v.addr := by
  obtain ⟨z,n,k⟩ := List.mem_flatMap.mp m
  obtain ⟨v,l,e⟩ := List.mem_map.mp k
  cases e
  refine ⟨_,n,rfl,v,?_,rfl⟩
  rcases List.mem_cons.mp l with rfl|l
  · exact List.mem_cons_self
  rcases List.mem_cons.mp l with rfl|l
  · exact .tail _ List.mem_cons_self
  exact .tail _ (.tail _ (List.mem_of_mem_dropLast l))

theorem covers (ok : Log.Facts x b h z) (m : v ∈ points z) :
    (v.addr,z.addr) ∈ touch z := by
  refine List.mem_map.mpr ⟨v,?_,rfl⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  rcases List.mem_cons.mp m with rfl|m
  · exact .tail _ List.mem_cons_self
  cases e : z.owner with
  | some o => rw [(ok.owner o e).2.empty] at m;contradiction
  | none =>
    obtain ⟨l,_,_,_,last⟩ := ok.span e
    have ne : z.inner ≠ [] := List.ne_nil_of_mem m
    rw [List.getLast?_append_of_ne_nil l ne,List.getLast?_eq_some_getLast ne] at last
    have eq := List.dropLast_append_getLast ne
    rw [Option.some.inj last] at eq
    rw [← eq] at m
    rcases List.mem_append.mp m with n|n
    · exact .tail _ (.tail _ n)
    rw [List.mem_singleton.mp n]
    exact .tail _ List.mem_cons_self

theorem inside (ok : Log.Facts x b h z) (m : v ∈ points z) : v ∈ x.all := by
  rcases List.mem_cons.mp m with rfl|m
  · exact ok.low.1
  rcases List.mem_cons.mp m with rfl|m
  · exact ok.high.1
  exact inAll (ok.sub.subset m)

theorem domain (files : Log.Files x h) (m : (i,a) ∈ batch x.both) :
    i ∈ x.all.map Loc.addr ∧ a ∈ x.bodyIds := by
  obtain ⟨z,n,rfl,v,l,rfl⟩ := member m
  obtain ⟨b,e⟩ := Log.group n
  exact ⟨List.mem_map_of_mem (inside (files.facts _ _ e) l),Log.siteAddr n⟩

theorem frame (sp : Split k h f) (sub : ∀ i a, (i,a) ∈ ws → i ∈ h.keys) :
    Split (applyAll k ws) (applyAll h ws) f := by
  induction ws generalizing k h with
  | nil => exact sp
  | cons w ws ih =>
    obtain ⟨i,a⟩ := w
    apply ih
    · refine ⟨?_,?_⟩
      · unfold stamp;rw [sp.eq,updField_union_left _ _ sp.sep]
        intro j e;cases e;exact Finmap.mem_keys.mp (sub _ _ List.mem_cons_self)
      rw [rows_disjoint_iff_keys,stamp,updField_keys,← rows_disjoint_iff_keys];exact sp.sep
    intro i a m
    rw [stamp,updField_keys];exact sub _ _ (.tail _ m)

theorem edited (files : Log.Files x h) :
    Relabel.Edited x (links (batch x.both)) h (applyAll h (batch x.both)) :=
  ⟨fun _ _ _ _ _ _ lk => hit lk _,fun _ n => away (fun _ m => n (domain files m).1)⟩

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
