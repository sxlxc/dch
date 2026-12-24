module

public import DCH.Hull.ChartRankPrepared
import Mathlib.Tactic

/-! After installing a rank, every active list and the free stack
are accessible again. The rewired headers remain separate from all slots. -/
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

variable {q : Slot.Mem} {r : Route h} {rest : List (Route h)} {e : Slot.Table h}
  {a : ℕ} {js pre ys : List ℕ} {y z : Rows 6}

theorem restored (ok : Slot.Ready e m q ids bs g r rest)
    (ext : Extension m k (ids.drop (plan g bs).levels) (a::js))
    (patch : Slot.Patch k y (.ptr (e.addr r))) (rew : Rewrite y z (a::pre))
    (sep : Slot.Separated e (pre++a::js)) (nd : (pre++a::js).Nodup)
    (path : Slot.Chain e.addr y (r::(plan g bs).first))
    (tab : Table e.addr z (pre.reverse++a::js) ((plan g bs).finish r)) :
    let hs := pre.reverse++a::js
    Slot.Ranked e z hs ((plan g bs).finish r) rest ∧
      Slot.Pool e z (q.reg 0) (q.reg 1) rest ∧ Slot.Separated e hs := by
  have permutation : (pre.reverse++a::js).Perm (pre++a::js) :=
    List.Perm.append_right _ (List.reverse_perm _)
  have sep' : Slot.Separated e (pre.reverse++a::js) :=
    fun i hi => sep i (permutation.subset hi)
  have unchanged (v) (hv : e.Known v) : z.lookup (e.addr v)=y.lookup (e.addr v) := by
    refine rew.outside _ (fun mem => sep _ ?_ _ hv rfl)
    rcases List.mem_cons.mp mem with eq|mem
    · exact List.mem_append_right _ (List.mem_cons.mpr (.inl eq))
    · exact List.mem_append_left _ mem
  obtain ⟨notFree,_,_,other⟩ := ok.active
  have pool := ok.pool.move (k:=k) (fun _ hv => ext.kept _ (ok.pool.table.mem hv))
  refine ⟨⟨tab,?_,permutation.nodup_iff.mpr nd,sep'.disjoint ok.names,ok.names,ok.distinct⟩,
    (pool.patch ok.known notFree patch).move unchanged,sep'⟩
  intro b hb
  have held (i) (hi : i∈b.map e.addr) : z.lookup i=y.lookup i := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact unchanged v (ok.names _ (List.mem_flatten.mpr ⟨b,hb,hv⟩))
  apply Slot.Chain.mono (m:=y) _ held
  rcases List.mem_append.mp hb with empty|full
  · obtain rfl := (List.mem_replicate.mp empty).2
    trivial
  rcases List.mem_cons.mp full with eq|old
  · rw [eq];exact path
  apply (ok.tail b old).mono
  intro i hi
  have avoid : e.addr r≠i := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact fun eq => other (List.mem_map.mpr ⟨v,List.mem_flatten.mpr ⟨b,old,hv⟩,eq.symm⟩)
  obtain ⟨_,rd⟩ := (ok.tail b old).lookup hi
  exact (patch.outside _ (by simp [avoid])).trans (ext.kept _ (Finmap.mem_of_lookup_eq_some rd))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
