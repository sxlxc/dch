module

public import DCH.Hull.ChartRankPrefix
import Mathlib.Tactic

/-! Heap effects of changing rank headers. Only named headers can be
written and all allocation links are preserved throughout. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {r w : Slot.Row} {a : ℕ} {ys : List ℕ} {z : Rows 6}

structure Rewrite (m k : Rows 6) (ids : List ℕ) : Prop where
  keys : k.keys=m.keys
  outside : ∀ i,i∉ids → k.lookup i=m.lookup i
  release : ∀ i v,m.lookup i=some v → ∃u,k.lookup i=some u ∧ u 5=v 5

theorem Rewrite.refl (m : Rows 6) (ids : List ℕ) : Rewrite m m ids :=
  ⟨rfl,fun _ _ => rfl,fun _ v rd => ⟨v,rd,rfl⟩⟩

theorem Rewrite.patch (hit : m.lookup a=some r) (same : w 5=r 5) :
    Rewrite m (m.insert a w) [a] := by
  refine ⟨?_,fun _ ne => Finmap.lookup_insert_of_ne _ (mt List.mem_singleton.mpr ne),?_⟩
  · ext i
    simp only [Finmap.mem_keys,Finmap.mem_insert]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ Finmap.mem_of_lookup_eq_some hit) id,Or.inr⟩
  · intro i v rd
    by_cases eq : i=a
    · subst i;cases Option.some.inj (rd.symm.trans hit)
      exact ⟨w,Finmap.lookup_insert _,same⟩
    · exact ⟨v,(Finmap.lookup_insert_of_ne _ eq).trans rd,rfl⟩

theorem Rewrite.trans (p : Rewrite m k ids) (q : Rewrite k z ys) :
    Rewrite m z (ids++ys) := by
  refine ⟨q.keys.trans p.keys,?_,?_⟩
  · intro i no
    exact (q.outside _ (fun hit => no (List.mem_append_right _ hit))).trans
      (p.outside _ (fun hit => no (List.mem_append_left _ hit)))
  · intro i row rd
    obtain ⟨_,hit,link⟩ := p.release _ _ rd
    obtain ⟨v,end_,same⟩ := q.release _ _ hit
    exact ⟨v,end_,same.trans link⟩

theorem Rewrite.away (p : Rewrite m k ids) (dis : m.Disjoint frame) :
    k.Disjoint frame := by
  intro i hi
  exact dis _ (show i∈m.keys by rw [←p.keys];exact hi)

theorem Rewrite.keep (p : Rewrite m k ids) {head : Word} (old : Slot.Release m head) :
    Slot.Release k head := by
  obtain ⟨xs,spine,nd,dom,eq⟩ := old
  refine ⟨xs,?_,nd,dom.trans p.keys.symm,eq⟩
  clear eq nd dom
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨v,hit,link⟩,tail⟩ := spine
    obtain ⟨r,rd,held⟩ := p.release _ _ hit
    exact ⟨⟨r,rd,held.trans link⟩,ih tail⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
