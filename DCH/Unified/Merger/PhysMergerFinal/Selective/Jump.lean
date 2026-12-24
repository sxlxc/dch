module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Drive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCourse
import Mathlib.Tactic

/-! The machine jumps from any covered locator to the first locator beyond its cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open FingerTree24Mut (Step)
open Finish.PinCourse
variable {pre mid tail : List Loc} {i : ℕ}

structure Skips (x : Data) (raw tail : List Loc) : Prop where
  split : ∃ mid, raw = mid ++ tail ∧ ∀ w ∈ mid, ¬Enabled x w
  active : ∀ w ∈ tail.head?, Enabled x w

theorem guarded_skip (graph : Graph x r base)
    (p : x.lane d = pre ++ v::(mid ++ tail)) (tag : v.shortcut = some i)
    (same : ∀ u ∈ mid, u.shortcut = some i) (out : ∀ u ∈ tail.head?, u.shortcut ≠ some i) :
    Skips x (mid ++ tail) tail := by
  induction mid generalizing pre v with
  | nil =>
    refine ⟨⟨[],rfl,by simp⟩,?_⟩
    cases tail with
    | nil => simp
    | cons w us =>
      intro a m
      obtain rfl : w = a := Option.some.inj m
      have cut : x.lane d = (pre++[v])++w::us := by simpa using p
      exact (enabled_iff graph cut).mpr (.inr ⟨v,by simp,fun eq => out w m (eq.symm.trans tag)⟩)
  | cons w ws ih =>
    have cut : x.lane d = (pre++[v])++w::(ws++tail) := by simpa using p
    have hit := same w List.mem_cons_self
    have bad : ¬Enabled x w := by rw [enabled_iff graph cut];simp [tag,hit]
    obtain ⟨⟨as,e,all⟩,act⟩ := ih cut hit (fun _ m => same _ (List.mem_cons_of_mem _ m))
    exact ⟨⟨w::as,by rw [List.cons_append,List.cons_append,e],by simp [bad];exact all⟩,act⟩

theorem plain_skip (graph : Graph x r base)
    (p : x.lane d = pre ++ v::vs) (free : v.shortcut = none) : Skips x vs vs := by
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  cases vs with
  | nil => simp
  | cons w us =>
    intro a m
    obtain rfl : w = a := Option.some.inj m
    have cut : x.lane d = (pre++[v])++w::us := by simpa using p
    rw [enabled_iff graph cut]
    cases w.shortcut <;> simp [free]

theorem Skips.fuel {p : ℝ} (skip : Skips x vs tail) (low : (v.eval τ).1 < p) :
    fuel x τ p tail + 1 ≤ fuel x τ p (v::vs) := by
  obtain ⟨⟨mid,rfl,_⟩,active⟩ := skip
  unfold fuel
  rw [bonus,ite_eq_left active]
  by_cases e : Enabled x v <;> simp [below,bonus,e,low]

theorem jump_raw (live : LiveGraph x r base g tab)
    (mask : Mask g h (schedule x)) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    (cut : x.lane d = pre ++ v::vs)
    (cur : Cursor s .nil .nil (ptr post) vs (z::(zs++post)))
    (saved : s.reg 27 = .ptr v.addr) (tag : s.reg 25 = optPtr v.shortcut) :
    ∃ y tail, (jump.toRoutine 20).Runs s y 5 s.size ∧ y.heap = s.heap ∧
      Port y (Ends.first tail) (z::zs) post ∧ Skips x vs tail := by
  have nd := laneUnique live.graph d
  rw [cut,List.map_append,List.map_cons] at nd
  have ne : s.reg 18 ≠ s.reg 27 := by
    rw [cur.lane,saved]
    exact (beforeStop (a:=[]) (by simpa only [List.nil_append] using nd)).symm
  cases hit : v.shortcut with
  | none =>
    have ev : jump.exec s = some s := by simp [jump,Step.exec,ne,tag,hit,optPtr,cur.nil]
    exact ⟨s,vs,(Step.sound _ _ ev).1,rfl,
      ⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,plain_skip live.graph cut hit⟩
  | some j =>
    have mv : v ∈ x.lane d := by simp [cut]
    have valid := live.graph.shortcut _ (inAll mv) j hit
    rw [DisjointCoreFront.lane_side live.graph mv] at valid
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp valid
    obtain ⟨_,u,br,_,rd,_,right⟩ := ends d c mc
    obtain ⟨mid,tail,rfl,inside⟩ := interior cut br hit
    obtain ⟨_,cache,agree⟩ := mask.rows _ _ (live.placed.cache u
      (List.mem_toFinset.mpr (inAll br.right)))
    have loc := (agree 6).resolve_right (fun bad => by have : Word.ptr u.addr = .nil := bad.2.1; contradiction)
    change _ = Word.ptr u.addr at loc
    let y := (s.put 26 (.ptr u.cache)).put 18 (.ptr u.addr)
    have ev : jump.exec s = some y := by
      simp +decide [jump,Step.exec,ne,cur.nil,tag,hit,optPtr,sp.read rd,right,sp.read cache,loc,y,Store.put]
    exact ⟨_,u::tail,(Step.sound _ _ ev).1,rfl,
      ⟨cur.tape,cur.root,rfl,cur.site,cur.nil,cur.head⟩,guarded_skip live.graph cut hit inside
        (by simpa using br.neRight)⟩

end DCH.Unified.Merger.PhysMergerFinal.Selective
