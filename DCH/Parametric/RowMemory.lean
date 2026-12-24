module

public import DCH.Parametric.TaggedPromotion
import Mathlib.Tactic

/-! Creation and reclamation of line-reference cells addressed by
the original chunk id. After an edit, exactly the surviving chunks
have nonempty cells. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic ChainTree IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical

def images (tag : Point→ℕ) (cs : List Piece) := cs.map (fun c => (c.name,bundleOf tag c))
def ids (cs : List Piece) := cs.map Piece.name

structure Memory (tag : Point→ℕ) (t : Table) (cs : List Piece) : Prop where
  current : Valid tag t cs
  outside : ∀ i,i∉ids cs→t i=bundle []
  unique : (ids cs).Nodup

theorem Memory.perm {tag t a b} (ok : Memory tag t a) (p : a.Perm b) : Memory tag t b := by
  let idsperm := p.map Piece.name
  exact ⟨fun c m => ok.current c (p.mem_iff.mpr m),fun i out => ok.outside i (fun m => out (idsperm.mem_iff.mp m)),idsperm.nodup_iff.mp ok.unique⟩

theorem Memory.empty (tag : Point→ℕ) : Memory tag RecordCatalog.empty [] := ⟨fun _ h => (List.not_mem_nil h).elim,fun _ _ => rfl,.nil⟩

theorem clear_in (t : Table) (cs : List Piece) (i : ℕ) (m : i∈ids cs) : clear t cs i=bundle [] := by
  induction cs generalizing t with
  | nil => contradiction
  | cons c cs ih =>
    change clear (Function.update t c.name (bundle [])) cs i=_
    by_cases has : i∈ids cs
    · exact ih _ has
    · rw [clear_out _ _ _ has]
      have eq := (List.mem_cons.mp m).resolve_right has
      exact eq ▸ Function.update_self ..

theorem images_ids (tag : Point→ℕ) (cs : List Piece) : (images tag cs).map Prod.fst=ids cs := by
  simp [images,ids,Function.comp_def]

theorem Memory.patch {tag t old stay} (m : Memory tag t (old++stay)) (fresh : List Piece)
    (room : (ids stay++ids fresh).Nodup) :
    Memory tag (install (clear t old) (images tag fresh)) (fresh++stay) := by
  have prior := List.nodup_append.mp (show (ids old++ids stay).Nodup from by simpa [ids] using m.unique)
  have nd := List.nodup_append.mp room
  have newIDs : Set.InjOn Piece.name {x | x∈fresh} := List.inj_on_of_nodup_map nd.2.1
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · apply install_at
      · exact List.mem_map_of_mem h
      · intro a seen eq
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
        exact congrArg (bundleOf tag) (newIDs hq h eq)
    · have oldmiss : c.name∉ids old := fun j => prior.2.2 _ j _ (List.mem_map_of_mem h) rfl
      have newmiss : c.name∉ids fresh := fun j => nd.2.2 _ (List.mem_map_of_mem h) _ j rfl
      rw [install_out _ _ _ (images_ids tag fresh ▸ newmiss),clear_out _ _ _ oldmiss]
      exact m.current _ (List.mem_append_right _ h)
  · intro i out
    have no : i∉ids fresh ∧ i∉ids stay := by simpa [ids] using out
    rw [install_out _ _ _ (images_ids tag fresh ▸ no.1)]
    by_cases oldmem : i∈ids old
    · exact clear_in t old i oldmem
    · rw [clear_out _ _ _ oldmem]
      apply m.outside;simpa [ids] using And.intro oldmem no.2
  · exact (List.perm_append_comm (l₁:=ids stay) (l₂:=ids fresh)).nodup_iff.mp room |> (by simpa [ids] using ·)

def allPieces {h} (xs : List (View h)) := xs.flatMap (fun (v : View h) => ChainTree.sequence v.tree)

theorem SlotPerm {h} {a b : List (View h)} (p : a.Perm b) : (allPieces a).Perm (allPieces b) :=
  p.flatMap_right _

theorem splicePerm {α} (l o r s : List α) : (l++o++r++s).Perm (o++(l++r++s)) := by
  simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=l) (l₂:=o)).append_right (r++s))

end DCH.Parametric.Outer.Catalog.RecordCatalog
