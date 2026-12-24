module
public import DCH.Unified.Merger.SpineCore.PinBank
public import DCH.Unified.Merger.SpineCore.PinSupport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}


/-- Suppress the pending assignment if this is a deep vertex. The first
marked vertex of a shortcut retains its pin. -/
def inspect : Op := .seq (.read 18 7 23) (.ifEq 23 20 .skip
  (.seq (.read 18 3 24) (.ifEq 24 20 (.clear 14)
    (.seq (.read 24 7 24) (.ifEq 23 24 (.clear 14) .skip)))))

theorem inspect_runs (live : LiveGraph x r base g tab) (st : State x g h) (sp : Split s.heap h f)
    {pre : List Loc} (cut : x.lane d = pre ++ v::vs) (cur : Cursor s a b head_ (v::vs) (z::zs)) :
    ∃ u, inspect.exec s = some u ∧ Cursor u a b head_ (v::vs) (z::zs) ∧
      u.heap = s.heap ∧ u.reg 14 = if Enabled x v then s.reg 14 else .nil := by
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = v := by simp [cut]
  obtain ⟨_,_,_,p,q,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have mv : v ∈ x.all := inAll (b:=d) (by simp [cut])
  have rd := sp.read (Extract.loc_read_mask live st.toMask mv
    (live.placed.loc v (List.mem_toFinset.mpr mv) _ lk))
  have ptr : s.reg 18 = .ptr v.addr := cur.lane
  let row := pinned (locRow v (prev ((x.lane d).map Loc.addr) pre.length)
    (next ((x.lane d).map Loc.addr) pre.length) p q) (tab v)
  have tag : row 7 = optPtr v.shortcut := rfl
  have link : row 3 = optPtr (pre.getLast?.map Loc.addr) := by
    change prev _ _ = _
    rw [prev,cut,List.map_append,←List.length_map (f:=Loc.addr) (as:=pre),List.take_left]
    simp
  change s.heap.lookup _ = some row at rd
  simp only [enabled_iff live.graph cut]
  cases hit : v.shortcut with
  | none =>
    refine ⟨s.put 23 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
    · simp +decide [inspect,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr]
    simp +decide [Store.put]
  | some j =>
    let y := s.put 23 (.ptr j)
    cases pre using List.reverseRecOn with
    | nil =>
      refine ⟨(y.put 24 .nil).put 14 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
      · simp +decide [inspect,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y]
      simp +decide [Store.put]
    | append_singleton l w =>
      obtain ⟨row',read,_,val,_⟩ := Ends.read (s:=s.base (R:=16) (K:=19)) live st.toMask sp
        (a:=w) (vs:=v::vs) (pre:=l) (d:=d) (by simpa using cut)
      change s.heap.lookup _ = _ at read
      let t := (y.put 24 (.ptr w.addr)).put 24 (optPtr w.shortcut)
      by_cases same : w.shortcut = some j
      · refine ⟨t.put 14 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
        · simp +decide [inspect,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val,same]
        simp +decide [Store.put,same]
      refine ⟨t,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
      · cases e : w.shortcut with
        | none => simp +decide [inspect,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val,e]
        | some i =>
          have ne : j ≠ i := by intro f;exact same (by rw [e,f])
          simp +decide [inspect,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val,e,ne]
      simp +decide [Store.put,same,t,y]

/-- Do not install a pin for a cell on the same side of the spine. -/
def filterSide : Op := .seqList [.read 18 4 22, .read 19 2 23, .read 23 1 23,
  .read 23 3 23, .ifEq 22 23 (.clear 14) .skip]

def guarded : Op := .seq inspect filterSide

theorem guarded_runs (live : LiveGraph x r base g tab) (st : State x g h) (sp : Split s.heap h f)
    (sv : Survey x r g τ c) (mz : z ∈ spine x)
    {pre : List Loc} (cut : x.lane d = pre ++ v::vs) (cur : Cursor s a b head_ (v::vs) (z::zs)) :
    ∃ u, guarded.exec s = some u ∧ Cursor u a b head_ (v::vs) (z::zs) ∧
      u.heap = s.heap ∧ u.reg 14 = if Enabled x v ∧ v.side ≠ z.polarity then s.reg 14 else .nil := by
  obtain ⟨y,seen,now,hp,flag⟩ := inspect_runs live st sp cut cur
  have part : Split y.heap h f := hp.symm ▸ sp
  have mv := inAll (show v ∈ x.lane d by simp [cut])
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = v := by simp [cut]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have rd := part.read (Extract.loc_read_mask live st.toMask mv
    (live.placed.loc v (List.mem_toFinset.mpr mv) _ lk))
  obtain ⟨_,rdz,lo,_⟩ := site live st.toMask mz
  obtain ⟨⟨_,read,_,ptr,_⟩,ma,_⟩ := (Compare.access live st.toMask part).bound z ((spine_scan x).sub mz) z.lo (by simp)
  obtain ⟨_,cache,get⟩ := st.read (live.placed.cache z.lo.vertex (List.mem_toFinset.mpr ma))
  have q := get 3 (by decide)
  change _ = TieBookWrapper.bit z.lo.vertex.side at q
  rw [sv.origin z mz ma] at q
  have vp : y.reg 18 = .ptr v.addr := now.lane
  have zp : y.reg 19 = .ptr z.addr := now.site
  let u := (y.put 22 (TieBookWrapper.bit v.side)).put 23 (TieBookWrapper.bit z.polarity)
  have ev : guarded.exec s = some (if v.side = z.polarity then u.put 14 .nil else u) := by
    have ne : TieBookWrapper.bit v.side = TieBookWrapper.bit z.polarity ↔ v.side = z.polarity := by
      cases v.side <;> cases z.polarity <;> simp [TieBookWrapper.bit]
    simp +decide [guarded,seen,filterSide,Step.seqList,Step.exec,Store.put,vp,zp,rd,part.read rdz,
      lo,read,ptr,part.read cache,q,u,DisjointCore.pinned,locRow,ne]
    split <;> rfl
  refine ⟨_,ev,?_,?_,?_⟩
  · split <;> exact ⟨now.tape,now.root,now.lane,now.site,now.nil,now.head⟩
  · split <;> exact hp
  by_cases same : v.side = z.polarity <;> simp +decide [same,u,Store.put,flag]

end Pin
end DCH.Unified.Merger.SpineCore.Init
