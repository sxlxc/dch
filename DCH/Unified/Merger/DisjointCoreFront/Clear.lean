module
public import DCH.Unified.Merger.DisjointCoreFront.Incompatibility
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr)
open TieBookWrapper (Heap Split)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f z : Heap} {b d : Bool} {i : ℕ}

def cleared (x : Data) (b : Bool) (i : ℕ) (d : Bool) :=
  rewire x b (setBypass (x.jump b) i d none)

theorem cleared_logical (l : Logical x I H u) (b : Bool) (i : ℕ) (d : Bool) :
    Logical (cleared x b i d) I H u := by
  apply rewire_logical l
  apply clear_owned l
  intro k e j hit
  rw [setBypass] at hit
  split at hit
  · contradiction
  exact hit

/-- Transfer the destructor partition to the heap actually written by the machine. -/
theorem rewired_graph (g : Graph x r h) {j : Links} (chain : Index x b j z)
    (frame : ∀ a ∉ nodes x b, z.lookup a = h.lookup a) : Graph (rewire x b j) r z := by
  obtain ⟨a,_,rep,keep⟩ := rewire_graph g chain.toLayout
  have live : Index x b (Function.update x.jump b j b) a := (rep.lanes b).tagged
  rw [Function.update_self] at live
  suffices a = z by rwa [← this]
  apply Finmap.ext_lookup
  intro m
  by_cases hit : m ∈ nodes x b
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hit
    have e : addr x b k = (nodes x b)[k] := by simp [addr,atAddr,hk]
    have lt : k < (path x b).length := by rwa [path_length]
    rw [← e,live.nodeRow k lt,chain.nodeRow k lt]
  exact (keep m hit).trans (frame m hit).symm

theorem clearSlot_runs {R : ℕ} {s : Store R 10} (g : Graph x r h)
    (l : Logical x I H u) (sp : Split s.heap h f) (hi : i < (path x b).length)
    (d : Bool) (src nil : Fin R) (node : s.reg src = .ptr (addr x b i)) (zero : s.reg nil = .nil) :
    ∃ t z, (rWrite src (bypassField d) nil).Runs s t 1 s.size ∧ t.reg = s.reg ∧
      Split t.heap z f ∧ z.keys = h.keys ∧ Graph (cleared x b i d) r z ∧
      Logical (cleared x b i d) I H u ∧
      ∀ a, a ≠ addr x b i → z.lookup a = h.lookup a := by
  have chain : Index x b (x.jump b) h := (g.lanes b).tagged
  have lk := chain.nodeRow i hi
  have run := rWrite_runs s src (bypassField d) nil node (sp.read lk)
  rw [zero] at run
  obtain ⟨out,keys,frame,_⟩ :=
    ptrChainTagged_set_bypass chain hi d none (by simp)
  have away := sp.sep _ (Finmap.mem_of_lookup_eq_some lk)
  refine ⟨_,_,run,rfl,sp.insert away _,keys,?_,cleared_logical l _ _ _,frame⟩
  exact rewired_graph g out (fun a m => frame a (fun e => m (e.symm ▸ node_mem hi)))

theorem clear_incoming (l : Logical x I H u) (g : Graph x r h) {j : ℕ}
    (hit : x.jump b i d = some j) :
    ∀ k, (cleared x b i d).jump b k d ≠ some j := by
  intro k
  simp only [cleared,rewire,Function.update_self,setBypass,and_true]
  split
  · simp
  next ne => exact fun e => ne (incoming_unique l e hit (lane_nodup g b))

end DCH.Unified.Merger.DisjointCoreFront
