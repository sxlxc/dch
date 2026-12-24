module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStart
import Mathlib.Tactic

/-! Link the deep packet without interpreting any of the three shortcut words. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

section
variable {s t : Full} {lo hi : Loc} {x : Data} {a : Anchors} {pkt : Word}
  {left right : Row} {patch h f : Heap} {e : Option Endpoints} {ls ns : List ℕ}


theorem pinPorts (cand : Picks (bank (core s)) x lo a.pivot hi pkt)
    (l : s.heap.lookup lo.addr = some left) (ll : left 5 = .ptr lo.node)
    (r : s.heap.lookup hi.addr = some right) (rr : right 5 = .ptr hi.node) :
    ∃ y, (loadLink.toRoutine (main 0)).Runs s y 8 s.size ∧ y.heap = s.heap ∧
      (core y).reg = (core s).reg ∧ (pins lo).atPorts (ports y) 22 17 ∧
      (pins hi).atPorts (ports y) 23 18 ∧
      ∀ j : Fin 35, j = 34 ∨ j = 4 ∨ j = 8 → (ports y).reg j = (ports s).reg j := by
  let y := (((s.put (linkPort 22) (.ptr lo.addr)).put (linkPort 23) (.ptr hi.addr)).put
    (linkPort 17) (.ptr lo.node)).put (linkPort 18) (.ptr hi.node)
  have before : s.reg (main 126) = .ptr lo.addr := cand.before
  have after : s.reg (main 127) = .ptr hi.addr := cand.after
  have ev : loadLink.exec s = some y := by
    simp [loadLink,Step.seqList,Step.exec,Store.put,y,off_port,before,after,l,r,ll,rr]
  have read (j : Fin 35) : (ports y).reg j = y.reg (linkPort j) := rfl
  refine ⟨y,(Step.sound _ (main 0) ev).1.mono (by decide) le_rfl,rfl,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · funext i
    change y.reg (main i) = s.reg (main i)
    simp [y,Store.put,off_port]
  case refine_6 =>
    intro j m
    rcases m with rfl|rfl|rfl <;> rw [read] <;>
      simp (disch := apply linkPort.injective.ne; decide) only [y,Store.put,Function.update_of_ne] <;> rfl
  all_goals
    rw [read]
    simp (disch := apply linkPort.injective.ne; decide) only
      [y,Store.put,Function.update_of_ne,Function.update_self]
    rfl

theorem wirePins (cand : Picks (bank (core s)) x lo a.pivot hi pkt)
    (sp : Split s.heap h f) (sub : ∀ i ∈ patch, i ∈ h)
    (l : h.lookup lo.addr = some left) (ll : left 5 = .ptr lo.node)
    (r : h.lookup hi.addr = some right) (rr : right 5 = .ptr hi.node)
    (lp : (pins lo).live h) (rp : (pins hi).live h)
    (ends : Ends (ports s) patch ls ns e) (nil : (ports s).reg 8 = .nil) :
    ∃ t, wire.Runs s t 29 s.size ∧ Split t.heap (linked h (pins lo) (pins hi) e) f ∧
      (core t).reg = (core s).reg := by
  obtain ⟨y,one,eq,reg,src,dst,keep⟩ := pinPorts cand (sp.read l) ll (sp.read r) rr
  have out : Split (ports y).heap h f := show Split y.heap h f from eq.symm ▸ sp
  have updated : Ends (ports y) patch ls ns e := by
    have heap : (ports y).heap = (ports s).heap := eq
    cases ends with
    | empty top => exact .empty ((keep 34 (by simp)).trans top)
    | segment ready mem u v w z =>
      unfold Endpoints.ready at ready
      exact .segment (by rw [Endpoints.ready,keep 34 (by simp),keep 4 (by simp),heap];exact ready)
        mem u v w z
  obtain ⟨z,run,res,_⟩ := linkPacket_runs out sub updated ((keep 8 (by simp)).trans nil) lp rp src dst
  have two := RegisterMap.runs _ linkPort y.reg run
  unfold SpineFront.ports at two
  rw [RegisterMap.store_gather] at two
  refine ⟨_,(Routine.seq_runs (main 19) one two).mono le_rfl (max_le le_rfl one.output_size),res,?_⟩
  rw [←reg]
  funext i
  exact RegisterMap.outside linkPort y.reg z.reg (fun j => (off_port i j).symm)


end

variable {M : ℕ → Prop} {idx : IncidentRec}

theorem strip (packed : Packed M h g) (a : Anchors) (idx : IncidentRec) :
    Packed M (stripped a idx h) (stripped a idx g) :=
  (((packed.erase _).erase _).erase _).erase _

theorem couple (packed : Packed M h g) (a b : DisjointCoreWindow.Pair) :
    Packed M (joinPair h a b) (joinPair g a b) :=
  (((packed.update _ 1 _ (by intros;decide)).update _ 3 _ (by intros;decide)).update _ 4 _
    (by intros;decide)).update _ 3 _ (by intros;decide)

theorem link (packed : Packed M h g) (lo hi : Loc) (e : Option Endpoints) :
    Packed M (DisjointCoreWindow.linked h (pins lo) (pins hi) e)
      (DisjointCoreWindow.linked g (pins lo) (pins hi) e) := by
  cases e
  · exact couple packed _ _
  exact couple (couple packed _ _) _ _

theorem compress_cells (packed : Packed M h g) (cells : PivotCells a idx h) :
    PivotCells a idx g := by
  obtain ⟨_,lk,cache,node,inc⟩ := cells.loc
  exact ⟨⟨_,packed.read lk,(compress_other (by decide)).trans cache,
    (compress_other (by decide)).trans node,(compress_other (by decide)).trans inc⟩,
    packed.mem.mpr cells.cache,packed.mem.mpr cells.node,packed.mem.mpr cells.incident,
    cells.distinct,cells.apart⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
