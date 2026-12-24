module
public import DCH.Unified.Merger.SpineCore.PinGuard
public import DCH.Unified.Merger.SpineFront.PostFront
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
variable {x : Data} {g h base f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {v a b : Loc} {s : Mem} {pre vs : List Loc}



theorem viewRead (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (cut : x.lane d = pre ++ a::vs) :
    ∃ row, s.heap.lookup a.addr = some row ∧ row 1 = first vs ∧
      row 7 = (if scalarTag g a.addr then .scalar 1 else optPtr a.shortcut) ∧ row 2 = .ptr a.cache := by
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = a := by simp [cut]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have m : a ∈ x.all := inAll (b:=d) (by simp [cut])
  refine ⟨_,sp.read (Extract.view_read_mask live mask m
    (live.placed.loc a (List.mem_toFinset.mpr m) _ lk)),?_,rfl,rfl⟩
  change next ((x.lane d).map Loc.addr) pre.length = _
  rw [next,cut,List.map_append,List.getElem?_append_right (by simp)]
  simp [first,front,List.head?_eq_getElem?]

theorem readAt (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (cut : x.lane d = pre ++ a::vs) (off : ¬scalarTag g a.addr) :
    ∃ row, s.heap.lookup a.addr = some row ∧ row 1 = first vs ∧
      row 7 = optPtr a.shortcut ∧ row 2 = .ptr a.cache := by
  simpa only [ite_eq_right off] using viewRead live mask sp cut

end Ends

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}


theorem implicit_lane (live : ViewGraph x r base g tab) (mv : v ∈ x.lane d)
    (yes : scalarTag g v.addr) : SpineFront.Sheltered (x.lane d) v := by
  have m := inAll mv
  obtain ⟨e,pre,w,y,q,tail,pos,addr,rest⟩ := live.interior _ m yes
  have my : y ∈ x.lane e := by simp [pos]
  have eq : y = v := by
    by_contra ne
    exact ((live.graph.separate (inAll my) m).2 ne).1 addr
  subst y
  obtain rfl := (DisjointCoreFront.lane_side live.graph my).symm.trans
    (DisjointCoreFront.lane_side live.graph mv)
  exact ⟨pre,w,q,tail,pos,rest⟩

theorem previous_tag (live : ViewGraph x r base g tab) {w : Loc} {pre : List Loc}
    (cut : x.lane d = pre ++ w::v::vs) (tag : scalarTag g w.addr) :
    w.shortcut = v.shortcut := by
  have old := implicit_lane live (show w ∈ x.lane d by simp [cut]) tag
  obtain ⟨_,_,_,_,eq,_,_,_,same⟩ := old.neighbors
    (DisjointCoreFront.lane_nodup live.graph d) cut
  exact same.symm.trans (congrArg Loc.shortcut (Option.some.inj eq).symm)

/-- Suppress the pending assignment if this is a deep vertex. The first
marked vertex of a shortcut retains its pin. -/
def inspectMasked : Op := .seq (.read 18 7 23) (.ifEq 23 20 .skip
  (.seq (.read 18 3 24) (.ifEq 24 20 (.clear 14)
    (.seq (.read 24 7 24) (.seq (.const 1 22) (.ifEq 22 24 (.clear 14)
      (.ifEq 23 24 (.clear 14) .skip)))))))

theorem inspectMasked_runs (live : ViewGraph x r base g tab) (st : State x g h) (sp : Split s.heap h f)
    (plain : ¬scalarTag g v.addr) {pre : List Loc} (cut : x.lane d = pre ++ v::vs) (cur : Cursor s a b head_ (v::vs) (z::zs)) :
    ∃ u, inspectMasked.exec s = some u ∧ Cursor u a b head_ (v::vs) (z::zs) ∧
      u.heap = s.heap ∧ u.reg 14 = if Enabled x v then s.reg 14 else .nil := by
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = v := by simp [cut]
  obtain ⟨_,_,_,p,q,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have mv : v ∈ x.all := inAll (b:=d) (by simp [cut])
  have rd := sp.read (Extract.view_read_mask live st.toMask mv
    (live.placed.loc v (List.mem_toFinset.mpr mv) _ lk))
  have ptr : s.reg 18 = .ptr v.addr := cur.lane
  let row := pinned (locRow v (prev ((x.lane d).map Loc.addr) pre.length)
    (next ((x.lane d).map Loc.addr) pre.length) p q) (tab v)
  have tag : row 7 = optPtr v.shortcut := rfl
  have link : row 3 = optPtr (pre.getLast?.map Loc.addr) := by
    change prev _ _ = _
    rw [prev,cut,List.map_append,←List.length_map (f:=Loc.addr) (as:=pre),List.take_left]
    simp
  rw [plainViewRow plain] at rd
  change s.heap.lookup _ = some row at rd
  simp only [enabled_iff live.graph cut]
  cases hit : v.shortcut with
  | none =>
    refine ⟨s.put 23 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
    · simp +decide [inspectMasked,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr]
    simp +decide [Store.put]
  | some j =>
    let y := s.put 23 (.ptr j)
    cases pre using List.reverseRecOn with
    | nil =>
      refine ⟨(y.put 24 .nil).put 14 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
      · simp +decide [inspectMasked,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y]
      simp +decide [Store.put]
    | append_singleton l w =>
      obtain ⟨row',read,_,val,_⟩ := Ends.viewRead (s:=s.base (R:=16) (K:=19)) live st.toMask sp
        (a:=w) (vs:=v::vs) (pre:=l) (d:=d) (by simpa using cut)
      change s.heap.lookup _ = _ at read
      by_cases implicit_ : scalarTag g w.addr
      · have both : x.lane d = l ++ w::v::vs := by simpa using cut
        have old : w.shortcut = some j := (previous_tag live both implicit_).trans hit
        rw [ite_eq_left implicit_] at val
        let t := ((y.put 24 (.ptr w.addr)).put 24 (.scalar 1)).put 22 (.scalar 1)
        refine ⟨t.put 14 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
        · simp +decide [inspectMasked,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val]
        simp +decide [Store.put,old]
      rw [ite_eq_right implicit_] at val
      let t := ((y.put 24 (.ptr w.addr)).put 24 (optPtr w.shortcut)).put 22 (.scalar 1)
      by_cases same : w.shortcut = some j
      · refine ⟨t.put 14 .nil,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
        · simp +decide [inspectMasked,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val,same]
        simp +decide [Store.put,same]
      refine ⟨t,?_,⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩,rfl,?_⟩
      · cases e : w.shortcut with
        | none => simp +decide [inspectMasked,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val,e]
        | some i =>
          have ne : j ≠ i := by intro f;exact same (by rw [e,f])
          simp +decide [inspectMasked,Step.exec,Store.put,ptr,cur.nil,rd,tag,hit,optPtr,link,y,t,read,val,e,ne]
      simp +decide [Store.put,same,t,y]

end Pin
end DCH.Unified.Merger.SpineCore.Init
