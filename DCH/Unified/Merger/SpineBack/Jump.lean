module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.CutResult
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Pin DisjointCoreCreate.Bridge
open FingerTree24Mut (Step)

variable {x : Data} {base g h f : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {d : Bool}
  {v : Loc} {vs raw more : List Loc} {s y : Machine}

/-- Advance from a clear vertex or from the first vertex of a cut. -/
inductive Hop (x : Data) (d : Bool) (a : Loc) (raw rest : List Loc) : Prop
  | direct (free : a.shortcut = none) (next : Ends.first raw = Ends.first rest)
  | across {b : Loc} {z : Cut} (mc : z ∈ x.cuts d) (hit : a.shortcut = some z.addr)
      (entry : ∃ l, Consecutive (x.lane d) l a ∧ DisjointCore.Bracket (x.lane d) z l b)
      (next : Ends.first rest = .ptr b.addr)

structure Track (x : Data) (d : Bool) (vs more : List Loc) : Prop where
  sub : (vs ++ more).Sublist (x.lane d)
  step : ∀ l a r, vs = l ++ a::r →
    ∃ pre raw, x.lane d = pre ++ a::raw ∧ Hop x d a raw (r ++ more)

theorem Track.tail (p : Track x d (v::vs) more) : Track x d vs more := by
  refine ⟨(List.sublist_cons_self _ _).trans p.sub,?_⟩
  exact fun l a r e => p.step (v::l) a r (congrArg (v::·) e)

/-- Every vertex of the track is eligible for a pin. -/
theorem Track.pinnedVertex (path : Track x d vs more)
    (dir : BareDirection τ A x d) (legal : A.Legal) (mv : v ∈ vs) : PinnedVertex τ A x d v := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem mv
  obtain ⟨pre,raw,lane,hop⟩ := path.step l v r eq
  have mem : v ∈ x.lane d := by simp [lane]
  cases hop with
  | direct free _ =>
    have vertex := vertex_of_lane dir legal mem
    have inside : v.eval τ ∈ clippedRegion (upperClosure (A.side d).toFinset) (x.family τ d) := by
      refine mem_clippedRegion.mpr ⟨vertex.1,fun k mk => le_of_not_gt fun lt => ?_⟩
      obtain ⟨z,mz,eval⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
      have hit := (dir.owners v mem z mz).mpr ⟨k,eval,lt⟩
      rw [free] at hit
      contradiction
    exact .inl ⟨inside,fun _ ha _ hb seg =>
      vertex.2 (mem_clippedRegion.mp ha).1 (mem_clippedRegion.mp hb).1 seg⟩
  | across mc hit entry _ =>
    obtain ⟨l,pair,br⟩ := entry
    exact .inr ⟨_,mc,l,pair,br.neLeft,hit⟩

def savePin : Op := .seq (.copy 18 27) (.read 18 7 25)

def jump : Op := .ifEq 18 27 .skip
  (.ifEq 25 20 .skip (.seq (.read 25 9 26) (.read 26 6 18)))

theorem savePinRuns (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) {pre : List Loc} (cut : x.lane d = pre ++ v::raw)
    {a b e : Word} {zs} (cur : Cursor s a b e (v::raw) zs) :
    ∃ t, (savePin.toRoutine 20).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      Cursor t a b e (v::raw) zs ∧ t.reg 25 = optPtr v.shortcut ∧ t.reg 27 = .ptr v.addr := by
  obtain ⟨_,lk,_,slot,_⟩ := Ends.read (s:=s.base (R:=16) (K:=19)) live mask sp cut
  change s.heap.lookup _ = _ at lk
  have ptr : s.reg 18 = .ptr v.addr := cur.lane
  let t := (s.put 27 (.ptr v.addr)).put 25 (optPtr v.shortcut)
  have ev : savePin.exec s = some t := by simp +decide [savePin,Step.exec,Store.put,ptr,lk,slot,t]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,rfl⟩

theorem jumpPast (same : s.reg 18 = s.reg 27) : (jump.toRoutine 20).Runs s s 5 s.size := by
  have ev : jump.exec s = some s := by simp [jump,Step.exec,same]
  exact (Step.sound _ _ ev).1

theorem jumpRuns (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (mask : Mask g h (schedule x)) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    {pre : List Loc} (cut : x.lane d = pre ++ v::raw) (hop : Hop x d v raw vs)
    {a b e : Word} {zs} (cur : Cursor s a b e raw zs)
    (saved : s.reg 27 = .ptr v.addr) (tag : s.reg 25 = optPtr v.shortcut) :
    ∃ y, (jump.toRoutine 20).Runs s y 5 s.size ∧ y.heap = s.heap ∧ Cursor y a b e vs zs := by
  have nd := laneUnique live.graph d
  rw [cut,List.map_append,List.map_cons] at nd
  have ne : s.reg 18 ≠ s.reg 27 := by
    rw [cur.lane,saved]
    exact (beforeStop (a:=[]) (by simpa only [List.nil_append] using nd)).symm
  cases hop with
  | direct free next =>
    have ev : jump.exec s = some s := by simp [jump,Step.exec,ne,tag,free,optPtr,cur.nil]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,cur.tape,cur.root,cur.lane.trans next,cur.site,cur.nil,cur.head⟩
  | @across u z mc hit entry next =>
    obtain ⟨_,v',stored,_,rd,_,right⟩ := ends d z mc
    obtain ⟨_,_,expected⟩ := entry
    obtain ⟨_,ord,run⟩ := stored.run.exists
    have dir := m.cert.directions d
    obtain ⟨_,pair,ext⟩ := Ends.leave_of ord stored.right stored.neRight run stored.nonempty
    have mu := expected.right
    have same := Ends.leave_guard dir m.pad.legal pair ext mu (Ends.owner_iff dir m.pad.legal mc expected)
    subst v'
    obtain ⟨_,cache,agree⟩ := mask.rows _ _ (live.placed.cache u (List.mem_toFinset.mpr (inAll mu)))
    have loc := (agree 6).resolve_right (fun bad => by have : Word.ptr u.addr = .nil := bad.2.1;contradiction)
    change _ = Word.ptr u.addr at loc
    let y := (s.put 26 (.ptr u.cache)).put 18 (.ptr u.addr)
    have ev : jump.exec s = some y := by
      simp +decide [jump,Step.exec,ne,cur.nil,tag,hit,optPtr,sp.read rd,right,sp.read cache,loc,y,Store.put]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,cur.tape,cur.root,next.symm,cur.site,cur.nil,cur.head⟩

end DCH.Unified.Merger.SpineBack
