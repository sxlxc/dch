module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseErase
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleared
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDeck
import Mathlib.Tactic

/-! An exposed and possibly empty interior stands ready for one insertion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


def strip (d : Bool) : Code := .seq 8 (retire d) (openTips.toRoutine 8)

def inside (us : List Loc) := us.tail.dropLast.map (wipe us)

structure Stripped (x : Data) (h : Heap) (root : ℕ) (d : Bool) (us : List Loc)
    (gone cs : List Cut) (k g : Heap) : Prop where
  removed : Removed root d h (x.cuts d) gone cs k
  trace : ∃ f, Frame x h root d us gone cs f ∧ agrees root (x.cuts d) f k
  state : State (cleared x d cs us) root (cleaned k us)
  links : ∀ b, Links (cleaned k us) root b ((cleared x d cs us).cuts b)
  packed : Packed (Shaded (cleared x d cs us) (inside us)) (cleaned k us) g

private theorem inside_spec (nd : ((l::vs).map Loc.addr).Nodup) (stop : (l::vs).getLast? = some r) :
    (∀ i, i ∈ (l::vs).map Loc.addr ↔
      i ∈ (inside (l::vs)).map Loc.addr ∨ i = l.addr ∨ i = r.addr) ∧
    ∀ i ∈ (inside (l::vs)).map Loc.addr, i ≠ l.addr ∧ i ≠ r.addr := by
  cases vs using List.reverseRecOn with
  | nil =>
    have eq : l = r := Option.some.inj stop
    subst r
    simp [inside]
  | append_singleton mid last =>
    change ((l::mid)++[last]).getLast? = some r at stop
    rw [List.getLast?_concat] at stop
    have eq := Option.some.inj stop
    subst r
    have ids : (inside (l::(mid++[last]))).map Loc.addr = mid.map Loc.addr := by
      rw [inside,List.tail_cons,List.dropLast_concat,List.map_map];rfl
    rw [ids]
    simp only [List.map_cons,List.map_append,List.map_nil,List.nodup_cons,List.nodup_append,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at nd ⊢
    refine ⟨by intro i;tauto,?_⟩
    intro i mi
    exact ⟨fun e => nd.1 (.inl (e ▸ mi)),fun e =>
      nd.2.2.2 _ mi _ rfl e⟩

theorem strip_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ (l::vs) ++ tail)
    (stop : (l::vs).getLast? = some r) (west : Separate (l::vs) pre) (east : Separate (l::vs) tail)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t gone cs k,
      (strip d).Runs s t (43*((visibleInside (l::vs)).length+gone.length)+25) s.size ∧
      Stripped x h root d (l::vs) gone cs k t.heap ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨u,gone,cs,run,fr,ptr,top,hdr,nil⟩ :=
    retire_runs a (links d) mask lane stop west east lo hi tag
  have sub : l::vs ⊆ x.lane d := by
    intro v mv;rw [lane];exact List.mem_append_left _ (List.mem_append_right _ mv)
  have open_ := openTips_runs (fr.live (sub List.mem_cons_self))
    (fr.live (sub (List.mem_of_getLast? stop))) ptr top nil
  obtain ⟨k,del,eq⟩ := fr.model
  have nd := (a.lanes d).unique
  rw [lane,List.map_append,List.map_append] at nd
  obtain ⟨span,apart⟩ := inside_spec (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1 stop
  have pack := pack_after (y:=cleared x d cs (l::vs)) fr lane west east del eq (fun _ => rfl)
    (fun _ => cleaned_lookup) span apart
  exact ⟨_,gone,cs,k,(Routine.seq_runs 8 run open_).mono (by omega)
    (by have := run.output_size;omega),⟨del,⟨_,fr,eq⟩,
    fr.cleared lane del eq,fr.cleared_links lane del eq links,pack⟩,ptr,top,hdr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
