module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SharedFrame
import Mathlib.Tactic

/-! The first publication can change the common root only at field
six. Hence a right slab whose temporary rows are elsewhere can follow
without requiring different roots. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Split)
open BackChain Retiring
open scoped Classical
namespace Shared
variable {h g f a b : Heap} {i : ℕ} {vs : List Loc} {p : Slab.Plan}

open Slab

def changed (p : Slab.Plan) : Finset ℕ :=
  (p.hook.pre.toList ++ p.hook.post.toList ++ p.stop.toList ++ p.vs.map Loc.addr).toFinset

theorem hook_read {e : Hook} {cs : List Cut}
    (pre : e.pre ≠ some i) (post : e.post ≠ some i) (cuts : i ∉ cs.map Cut.addr) :
    Fields h (e.result 6 cs h) i inspected := by
  have head : (cs.map Cut.addr).head? ≠ some i := fun eq => cuts (List.mem_of_head? eq)
  have last : tail cs none ≠ some i := fun eq =>
    cuts (List.mem_of_getLast? (by simpa [tail] using eq))
  intro r lk
  rw [Hook.result,updField_lookup_ne _ _ post,updField_lookup_ne _ _ head,Hook.forward]
  cases eq : e.pre with
  | some j =>
    have off : some j ≠ some i := eq ▸ pre
    rw [updField_lookup_ne _ _ off,updField_lookup_ne _ _ last]
    exact ⟨_,lk,fun _ _ => rfl⟩
  | none =>
    obtain ⟨_,rd,fields⟩ := SpineFront.read_update ((updField_lookup_ne 2 (optPtr e.post) last).trans lk)
      (some e.root) 6 (if Mark.frontCut cs = .nil then optPtr e.post else Mark.frontCut cs)
    refine ⟨_,rd,fun j m => (fields j).trans (ite_eq_right fun hit => ?_)⟩
    exact (show ¬inspected 6 by decide) (hit.2 ▸ m)

theorem result_read (out : Slab.Result p 6 f h)
    (live : i ∈ f.keys) (off : i ∉ changed p) : Fields f h i inspected := by
  obtain ⟨g,pub,hp⟩ := out.output
  obtain ⟨b,cs,ws,apart,tape,_,_,tr,rfl⟩ := pub.parts
  have pre : p.hook.pre ≠ some i := fun e => off (by simp [changed,e])
  have post : p.hook.post ≠ some i := fun e => off (by simp [changed,e])
  have stop : p.stop ≠ some i := fun e => off (by simp [changed,e])
  have lane : i ∉ p.vs.map Loc.addr := fun e => off (by simp [changed,e])
  have bOff : i ∉ b := fun mem => apart _ mem (Finmap.mem_keys.mp live)
  have cuts : i ∉ cs.map Cut.addr := by
    intro e
    apply bOff
    rw [←Finmap.mem_keys,tape.keys]
    exact List.mem_toFinset.mpr ((Cut.addr_sub _).subset e)
  have mark : i ∉ Mark.keys ws := by
    intro m
    obtain ⟨⟨v,c⟩,mv,rfl⟩ := List.mem_map.mp m
    exact lane (List.mem_map_of_mem (tr.mem mv).1)
  rw [hp]
  refine Fields.trans (Fields.of_eq ?_) ((hook_read pre post cuts).trans
    (.of_eq (updField_lookup_ne _ _ stop)))
  rw [Mark.away mark,Finmap.lookup_union_right bOff,clear_away lane]

variable {q : DisjointCoreBack.Plan} {h₀ h₁ bL aL fL bR aR fR : Heap}

theorem cutInput
    (left : Slab.Footprint q.left h₀ bL aL fL) (right : Slab.Footprint q.right h₁ bR aR fR)
    (keepLeft : ∀ qs rs h, Bridged q qs rs h → Agrees h₀ h (Slab.readRows q.left bL aL fL))
    (keepPayload : ∀ qs rs h, Bridged q qs rs h → ∀ f, Slab.Ready q.left h f →
      bR.keys ∪ aR.keys ∪ fR.keys ⊆ f.keys ∧ Agrees h₁ f (bR.keys ∪ aR.keys ∪ fR.keys))
    (separate : Disjoint (bR.keys ∪ aR.keys) q.left.writeRows)
    (apart : Disjoint fR.keys (changed q.left)) :
    ∀ qs rs h, Bridged q qs rs h → ∃ f, CutInput q.left q.right h f := by
  intro qs rs h bridged
  obtain ⟨f,ready⟩ := Slab.Ready.frame_preserve left (keepLeft qs rs h bridged)
  obtain ⟨live,keep⟩ := keepPayload qs rs h bridged f ready
  refine ⟨f,ready,fun _ out => ⟨_,preserve right ?_ ?_⟩⟩
  · have one := out.agrees (Finset.subset_union_left.trans live) separate
    exact fun i m => (one i m).trans (keep _ (Finset.mem_union_left _ m))
  intro i m
  have mem := Finset.mem_union_right (bR.keys ∪ aR.keys) m
  exact Fields.trans (Fields.of_eq (keep _ mem)) (result_read out (live mem)
    (fun n => Finset.disjoint_left.mp apart m n))

end Shared
end DCH.Unified.Merger.PhysMergerFinal.Finish
