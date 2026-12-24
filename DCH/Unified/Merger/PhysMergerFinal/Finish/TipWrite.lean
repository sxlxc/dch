module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Ends
import Mathlib.Tactic

/-! Read both extreme hidden vertices. When they differ, overwrite the
missing endpoint in its existing three-word cache and clear the one
covered vertex becoming a guard. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}


def reach (east : Bool) (i : Fin 8) : Step 8 10 := .seqList
  [.read 0 (nearField east) i,.read i 6 i,.read i (stepField east) i]

def definition (east : Bool) : Fin 10 := if east then 0 else 1

def fetch (east : Bool) : Step 8 10 := .seqList
  [.read 0 (definition east) 4,.read 1 2 3,.read 3 0 5,.read 3 1 6,.read 3 2 7]
def replace : Step 8 10 := .seqList [.write 4 0 5,.write 4 1 6,.write 4 2 7]
def reset (east : Bool) : Step 8 10 := .seqList
  [.write 0 (nearField east) 3,.clear 5,.write 1 7 5]

def shortenStep (east : Bool) : Step 8 10 := .seqList
  [reach east 1,reach (!east) 2,.ifEq 1 2 .skip (.seqList [fetch east,replace,reset east])]

def installed (g : Heap) (east : Bool) (c : Cut) (v : Loc) : Heap :=
  let h := g.insert (tip east c).cache (cutPointRow v.point)
  updField (updField h (some c.addr) (nearField east) (.ptr v.cache)) (some v.addr) 7 .nil

theorem reach_exec (head : m.reg 0 = .ptr c.addr) {row : Row} (rd : m.heap.lookup c.addr = some row)
    (path : Inward m.heap row east v) (i : Fin 8) :
    (reach east i).exec m = some (m.put i (.ptr v.addr)) := by
  obtain ⟨_,_,_,_,port,low,pin,lk,n⟩ := path
  simp [reach,Step.seqList,Step.exec,Store.put,head,rd,port,low,pin,lk,n]

private theorem write_exec (m : Tip.Scratch) {j : ℕ} (base src : Fin 8) (col : Fin 10)
    (ptr : m.reg base = .ptr j) (mem : j ∈ m.heap.keys) :
    (Step.write base col src).exec m =
      some ⟨m.reg,updField m.heap (some j) col (m.reg src)⟩ := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  simp [Step.exec,ptr,rd,updField]

private theorem written (p q : TaggedPoint) :
    Function.update (Function.update (Function.update (cutPointRow p) 0
      (.scalar q.pt.1)) 1 (.scalar q.pt.2)) 2 (.scalar q.tag.code) = cutPointRow q := by
  funext j
  fin_cases j <;> simp +decide [cutPointRow]

theorem replace_exec {j : ℕ} {p q : TaggedPoint}
    (ptr : m.reg 4 = .ptr j) (x : m.reg 5 = .scalar q.pt.1)
    (y : m.reg 6 = .scalar q.pt.2) (tag : m.reg 7 = .scalar q.tag.code)
    (rd : m.heap.lookup j = some (cutPointRow p)) :
    replace.exec m = some ⟨m.reg,m.heap.insert j (cutPointRow q)⟩ := by
  simp [replace,Step.seqList,Step.exec,ptr,x,y,tag,rd,written]

theorem reset_exec (east : Bool) (head : m.reg 0 = .ptr c.addr)
    (first : m.reg 1 = .ptr v.addr) (pt : m.reg 3 = .ptr v.cache)
    (mc : c.addr ∈ m.heap.keys) (mv : v.addr ∈ m.heap.keys) :
    (reset east).exec m = some ⟨(m.put 5 .nil).reg,
      updField (updField m.heap (some c.addr) (nearField east) (.ptr v.cache))
        (some v.addr) 7 .nil⟩ := by
  apply Step.exec_seq (write_exec m 0 3 (nearField east) head mc)
  rw [pt]
  let n : Tip.Scratch := ⟨m.reg,updField m.heap (some c.addr) (nearField east) (.ptr v.cache)⟩
  change (Step.seq (.clear 5) (.write 1 7 5)).exec n = _
  rw [Step.exec,Step.exec]
  exact write_exec (n.put 5 .nil) 1 5 7 (by simp +decide [Store.put,n,first]) (by
    simp [Store.put,n,mv])

def inputs (c : Cut) (v : Loc) (i : ℕ) (m : Tip.Scratch) :=
  m.reg 0 = .ptr c.addr ∧ m.reg 1 = .ptr v.addr ∧ m.reg 2 = .ptr i

theorem update_exec {i : ℕ} (east : Bool) (pins : PinnedLane x m.heap b)
    (mc : c ∈ x.cuts b) (mv : v ∈ x.lane b) (ins : inputs c v i m) :
    ∃ t, (Step.seqList [fetch east,replace,reset east]).exec m = some t ∧
      t.heap = installed m.heap east c v ∧ inputs c v i t := by
  obtain ⟨head,first,last⟩ := ins
  obtain ⟨⟨l,r⟩,_,_,_,_,row,lk,west,right,_⟩ := pins.pins _ _ mc
  obtain ⟨a,d,e⟩ := List.append_of_mem mv
  obtain ⟨q,rd,_,cache,_⟩ := pins.links _ _ _ e
  obtain ⟨_,at_,px,py,pt⟩ := pins.caches _ mv
  have src : row (definition east) = .ptr (tip east c).cache := by
    cases east
    · exact right
    exact west
  have dst : m.heap.lookup (tip east c).cache = some (cutPointRow (tip east c).point) := by
    cases east
    · exact r
    exact l
  let n := (((((m.put 4 (.ptr (tip east c).cache)).put 3 (.ptr v.cache)).put
    5 (.scalar v.point.pt.1)).put 6 (.scalar v.point.pt.2)).put 7 (.scalar v.point.tag.code))
  have read : (fetch east).exec m = some n := by
    simp +decide [fetch,Step.exec,Step.seqList,head,first,lk,src,rd,cache,at_,px,py,pt,Store.put,n]
  have put := replace_exec (m:=n) (q:=v.point) (by rfl) (by rfl) (by rfl) (by rfl) dst
  let y : Tip.Scratch := ⟨n.reg,n.heap.insert (tip east c).cache (cutPointRow v.point)⟩
  have keep : y.heap.keys = m.heap.keys := by
    rw [show y.heap = m.heap.insert (tip east c).cache (cutPointRow v.point) from rfl,
      keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some dst)]
  have upd := reset_exec (m:=y) (v:=v) (c:=c) east
    (by simp +decide [y,n,Store.put,head]) (by simp +decide [y,n,Store.put,first])
    (by rfl) (by rw [keep];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))
    (by rw [keep];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  refine ⟨_,Step.exec_seq read (Step.exec_seq put upd),rfl,?_⟩
  simp +decide [inputs,Store.put,y,n,head,first,last]

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
