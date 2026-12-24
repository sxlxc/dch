module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentBank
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

def lookup (i : ℕ) (old : Option ℕ) : Writes → Option ℕ
  | [] => old
  | (j,a)::ws => lookup i (if i = j then some a else old) ws

def links (ws : Writes) : Relabel.Links := ⟨fun v => lookup v.addr v.incident ws,Loc.shortcut⟩

theorem lookup_mem {old : Option ℕ} (e : lookup i old ws = some a) :
    (i,a) ∈ ws ∨ old = some a := by
  induction ws generalizing old with
  | nil => exact .inr e
  | cons w ws ih =>
    obtain ⟨j,k⟩ := w
    rcases ih e with m|p
    · exact .inl (.tail _ m)
    split at p
    · rename_i eq;cases eq;cases p;exact .inl List.mem_cons_self
    exact .inr p

theorem lookup_some (old : Option ℕ) (m : (i,a) ∈ ws) : (lookup i old ws).isSome := by
  suffices old.isSome ∨ (i,a) ∈ ws → (lookup i old ws).isSome from this (.inr m)
  clear m
  induction ws generalizing old with
  | nil => simp [lookup]
  | cons w ws ih =>
    obtain ⟨j,k⟩ := w
    rw [lookup]
    intro h
    apply ih
    split
    · exact .inl rfl
    rename_i ne
    simpa [ne] using h

theorem hit {c d : Word} (lk : h.lookup v.addr = some (locRow v w u c d)) (ws : Writes) :
    (applyAll h ws).lookup v.addr = some (locRow (Relabel.loc (links ws) v) w u c d) := by
  induction ws generalizing h v with
  | nil => exact lk
  | cons e ws ih =>
    obtain ⟨j,k⟩ := e
    rw [applyAll]
    by_cases eq : v.addr = j
    · subst j
      let y := {v with incident := some k}
      have e : Function.update (locRow v w u c d) 6 (.ptr k) =
          locRow y w u c d := by funext j;fin_cases j <;> rfl
      have rd := updField_lookup_self 6 (.ptr k) lk
      rw [e] at rd
      have same : Relabel.loc (links ((v.addr,k)::ws)) v = Relabel.loc (links ws) y := by
        simp [Relabel.loc,links,lookup,y]
      rw [same];exact ih (v:=y) rd
    have same : Relabel.loc (links ((j,k)::ws)) v = Relabel.loc (links ws) v := by
      simp [Relabel.loc,links,lookup,eq]
    rw [same]
    exact ih ((updField_lookup_ne _ _ (by simpa using Ne.symm eq)).trans lk)

theorem away (fr : ∀ a, (i,a) ∉ ws) : (applyAll h ws).lookup i = h.lookup i := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨j,a⟩ := w
    have ne : j ≠ i := by rintro rfl;exact fr a List.mem_cons_self
    exact (ih (h:=stamp h j a) (fun a m => fr a (.tail _ m))).trans
      (updField_lookup_ne _ _ (by simpa using ne))

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
