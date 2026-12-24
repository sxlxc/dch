module
public import DCH.Unified.Merger.DisjointCoreFront.Unhook
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open TaggedBridgeSearch PointerBridgeSearch
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- Both bypass fields on both lanes are free of the retiring address. -/
structure Isolated (x : Data) (h : Heap) (v : Loc) : Prop where
  incoming : ∀ b i, i < (path x b).length → ∀ row, h.lookup (addr x b i) = some row →
    ∀ d, row (bypassField d) ≠ .ptr v.node
  outgoing : ∀ row, h.lookup v.node = some row → ∀ d, row (bypassField d) = .nil

variable {x : Data} {b : Bool} {r k j : ℕ} {h f : Heap} {v : Loc}
  {I J : Inputs} {K G : Finset Point} {u : Point → ℕ} {p : Point}
  {d : Directory} {low : Bool} {xs : List Point}

theorem isolated (g : Graph x r h) (l : Logical x I K u)
    (pos : (x.lane b)[j]? = some v) (vis : v ∈ x.hull)
    (no : ∀ i dir, x.jump b i dir ≠ some j) : Isolated x h v := by
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp pos
  have lt : j < (path x b).length := by simpa [path_length,nodes] using hj
  have loc : addr x b j = v.node := by simp [addr,nodes,MergerReplace.Search.atAddr,hj,eq]
  constructor
  · intro c i hi row lk dir hit
    have live : Index x c (x.jump c) h := (g.lanes c).tagged
    obtain rfl := Option.some.inj (lk.symm.trans (live.nodeRow i hi))
    have dest : linkWord (addr x c) (x.jump c i dir) = .ptr v.node := by cases dir <;> exact hit
    cases e : x.jump c i dir with
    | none => simp [e,linkWord] at dest
    | some n =>
      rw [e,linkWord] at dest
      have len := (live.directed i hi dir n e).1
      have ne : n < (x.lane c).length := by simpa [path_length,nodes] using len
      have same := Word.ptr.inj dest
      simp only [addr,nodes,MergerReplace.Search.atAddr,List.getElem?_map,List.getElem?_eq_getElem ne,
        Option.map_some,Option.getD_some] at same
      have nd := (List.nodup_cons.mp g.unique).2
      have simple := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.1
      have vEq := List.inj_on_of_nodup_map simple (inAll (b:=c) (List.getElem_mem ne))
        (g.hull vis) same
      have side := (lane_side g (List.mem_of_getElem? pos)).symm.trans
        (lane_side g (b:=c) (v:=v) (vEq ▸ List.getElem_mem ne))
      subst c
      have nj := (lane_nodup g b).getElem_inj_iff.mp (vEq.trans eq.symm)
      exact no i dir (nj ▸ e)
  intro row lk dir
  have live : Index x b (x.jump b) h := (g.lanes b).tagged
  rw [← loc] at lk
  obtain rfl := Option.some.inj (lk.symm.trans (live.nodeRow j lt))
  suffices linkWord (addr x b) (x.jump b j dir) = .nil by cases dir <;> exact this
  rw [no_outgoing g l pos vis dir];rfl

theorem same_core {y : Data} {w : Heap} (base : Bases d I x h) (price : k = charge I x)
    (graph : Graph y r w) (logic : Logical y I K u) (keys : w.keys = h.keys)
    (same : y = {x with jump := y.jump}) :
    Bases d I y w ∧ k = charge I y ∧ DraftRep d r I K u k w := by
  have dir : Bases d I y w := by
    rw [same];exact ⟨by rw [keys];exact base.outside,base.inj,base.realBase⟩
  have cost : k = charge I y := by rw [same];exact price
  exact ⟨dir,cost,⟨y,graph,logic,dir,cost⟩⟩

end DCH.Unified.Merger.DisjointCoreFront
