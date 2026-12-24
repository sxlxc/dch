module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Jump
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewDrive
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Drive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCourse
import Mathlib.Tactic

/-! The machine jumps from any covered locator to the first locator beyond its cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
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

theorem saveViewRuns (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) {pre : List Loc} (cut : x.lane d = pre ++ v::vs) (plain : ¬scalarTag g v.addr)
    {a b e : Word} {zs} (cur : Cursor s a b e (v::vs) zs) :
    ∃ t, (savePin.toRoutine 20).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      Cursor t a b e (v::vs) zs ∧ t.reg 25 = optPtr v.shortcut ∧ t.reg 27 = .ptr v.addr := by
  obtain ⟨_,lk,_,slot,_⟩ := Ends.readAt (s:=s.base (R:=16) (K:=19)) live mask sp cut plain
  change s.heap.lookup _ = _ at lk
  have ptr : s.reg 18 = .ptr v.addr := cur.lane
  let t := (s.put 27 (.ptr v.addr)).put 25 (optPtr v.shortcut)
  have ev : savePin.exec s = some t := by simp +decide [savePin,Step.exec,Store.put,ptr,lk,slot,t]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,rfl⟩

theorem jump_raw (live : ViewGraph x r base g tab)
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

end DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
