module
public import DCH.Unified.Merger.SpineBack.OwnerPair
import Mathlib.Tactic

/-! Read the neighboring header pointer before writing both incident links of a crossing. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
open Cross Axis Overlay Historical Seeding DisjointCoreFront
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Touch
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {z : SiteData} {o : OwnerRec} {p q : List SiteData} {high : Bool}
  {dst left right : Option ℕ} {s : Mem}

def copyBoth (high : Bool) : Micro := .ifEq 6 2 .skip
  (.seq (.read 1 (if high then 8 else 7) 7)
    (.seq (.write 6 6 (if high then 1 else 7)) (.write 6 7 (if high then 7 else 1))))

def visitBoth (high : Bool) : Micro := .seq (.read 1 (col high) 4) (.seq (.read 4 0 5)
  (.ifEq 5 3 (.seq (follow high) (copyBoth high)) .skip))

theorem copy_exec (high : Bool) (ptr : s.reg 6 = optPtr dst) (nil : s.reg 2 = .nil)
    (cur : s.reg 1 = .ptr z.addr) (ok : Valid s.heap dst)
    {row : Row} (lk : s.heap.lookup z.addr = some row)
    (l : row 7 = optPtr (p.getLast?.map SiteData.addr))
    (n : row 8 = optPtr (q.head?.map SiteData.addr)) :
    ∃ t, (copyBoth high).exec s = some t ∧
      t.heap = patch dst (previous high p z) (next_ high z q) s.heap ∧
      t.reg 1 = .ptr z.addr ∧ t.reg 2 = .nil ∧ t.reg 3 = s.reg 3 ∧ t.reg 0 = s.reg 0 := by
  cases dst with
  | none => exact ⟨_,by simp [copyBoth,Step.exec,ptr,nil,optPtr],rfl,cur,nil,rfl,rfl⟩
  | some j =>
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (ok j rfl))
    cases high <;> simp +decide [copyBoth,Step.exec,ptr,nil,optPtr,Store.put,cur,lk,rd,patch,
      previous,next_,updField,l,n]

theorem visit_exec (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (m : Model τ A I x c) (links : SitesLinked x h)
    (seq : spine x = p ++ z::q) (cur : s.reg 1 = .ptr z.addr)
    (nil : s.reg 2 = .nil) (zero : s.reg 3 = .scalar 0) (high : Bool) :
    ∃ y, (visitBoth high).exec s = some y ∧ y.heap = done_ tab high p z q s.heap ∧
      y.reg 1 = .ptr z.addr ∧ y.reg 2 = .nil ∧ y.reg 3 = .scalar 0 ∧ y.reg 0 = s.reg 0 := by
  have mz : z ∈ spine x := by simp [seq]
  obtain ⟨⟨⟨_,lk,edge⟩,bound⟩,hit⟩ := routeView live mask sp m mz high
  obtain ⟨_,rd,k,_⟩ := id bound
  let b := Pin.edge high z
  let u := (s.put 4 (.ptr b.addr)).put 5 (.scalar b.kind.code)
  have pre : (visitBoth high).exec s = if b.kind.code = 0 then
      ((follow high).exec u).bind (copyBoth high).exec else some u := by
    by_cases e : (Pin.edge high z).kind.code = 0 <;>
      simp +decide [visitBoth,Step.exec,Store.put,cur,lk,edge,rd,k,zero,u,b,e]
  rw [pre]
  by_cases e : (Pin.edge high z).kind = .equality
  · let y := u.put 6 (optPtr (target tab high z))
    have run := follow_exec (s:=u) (hit e) rfl bound
    obtain ⟨_,read,l,n⟩ := links p z q seq
    obtain ⟨t,ev,hp,one,two,three,keep⟩ := copy_exec (s:=y) high rfl nil cur
      (active mask sp (allowedView live mz high)) (sp.read read) l n
    rw [ite_eq_left (by simp [b,e,Kind.code]),run,Option.bind_some]
    exact ⟨t,ev,hp,one,two,three.trans zero,keep⟩
  have miss : target tab high z = none := by simp [Cross.target,sourceOf,e]
  have ne : b.kind.code ≠ 0 := by
    change b.kind ≠ .equality at e
    cases h : b.kind <;> first | exact (e h).elim | norm_num [Kind.code]
  rw [ite_eq_right ne]
  exact ⟨_,rfl,by rw [done_,miss];rfl,cur,nil,zero,rfl⟩


end Touch
end DCH.Unified.Merger.SpineBack
