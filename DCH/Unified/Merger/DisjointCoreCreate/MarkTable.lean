module
public import DCH.Unified.Merger.DisjointCoreCreate.RelabelLane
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

namespace Mark

def keys (ws : Writes) := ws.map fun pair => pair.1.addr
def table (i : ℕ) : Writes → Option ℕ
  | [] => none
  | (v,c)::ws => if i = v.addr then some c.addr else table i ws
def links (ws : Writes) : Relabel.Links := ⟨Loc.incident,fun v => table v.addr ws⟩

variable {h f k : Heap} {ws : Writes} {x : Data} {i j : ℕ} {v : Loc} {c : Cut}

theorem lookup (nd : (keys ws).Nodup) :
    table i ws = some j ↔ ∃ v c, (v,c) ∈ ws ∧ i = v.addr ∧ j = c.addr := by
  induction ws with
  | nil => simp [table]
  | cons w ws ih =>
    obtain ⟨v,c⟩ := w
    obtain ⟨fr,n⟩ := List.nodup_cons.mp nd
    rw [table]
    split
    · rename_i eq
      subst i
      constructor
      · intro e;exact ⟨v,c,List.mem_cons_self,rfl,Option.some.inj e.symm⟩
      rintro ⟨u,d,m,e,rfl⟩
      rcases List.mem_cons.mp m with z|z
      · cases z;rfl
      exact (fr (List.mem_map.mpr ⟨(u,d),z,e.symm⟩)).elim
    rename_i ne
    rw [ih n]
    constructor
    · rintro ⟨u,d,m,a,b⟩;exact ⟨u,d,.tail _ m,a,b⟩
    rintro ⟨u,d,m,a,b⟩
    rcases List.mem_cons.mp m with z|z
    · cases z;contradiction
    exact ⟨u,d,z,a,b⟩

theorem append (h : Heap) (l r : Writes) :
    applyWrites h (l++r) = applyWrites (applyWrites h l) r := by
  induction l generalizing h with
  | nil => rfl
  | cons w l ih => exact ih _

theorem sameKeys (h : Heap) (ws : Writes) : (applyWrites h ws).keys = h.keys := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih => exact (ih _).trans (updField_keys ..)

theorem frame (p : TieBookWrapper.Split k h f) (sub : ∀ i ∈ keys ws, i ∈ h.keys) :
    TieBookWrapper.Split (applyWrites k ws) (applyWrites h ws) f := by
  induction ws generalizing k h with
  | nil => exact p
  | cons w ws ih =>
    obtain ⟨v,c⟩ := w
    apply ih
    · refine ⟨?_,?_⟩
      · unfold stamp;rw [p.eq,updField_union_left _ _ p.sep]
        intro i e;cases e;exact Finmap.mem_keys.mp (sub _ List.mem_cons_self)
      rw [rows_disjoint_iff_keys,stamp,updField_keys,← rows_disjoint_iff_keys];exact p.sep
    intro i m
    rw [stamp,updField_keys];exact sub _ (.tail _ m)

theorem away (fr : i ∉ keys ws) : (applyWrites h ws).lookup i = h.lookup i := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨v,c⟩ := w
    obtain ⟨ne,n⟩ := not_or.mp (mt List.mem_cons.mpr fr)
    exact (ih n).trans (updField_lookup_ne _ _ (by simpa using Ne.symm ne))

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
