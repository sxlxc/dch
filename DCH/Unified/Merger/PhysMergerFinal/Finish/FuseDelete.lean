module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordPlan
import Mathlib.Tactic

/-! Remove one doubly linked cut and its private copies. Fields 8 and 9
are live pins, so this operation does not assume a scrubbed cut row. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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


structure Remove (h : Heap) (root : ℕ) (c : Cut) (p q : Option ℕ) : Prop where
  header : ∃ row, h.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧
    row 1 = .ptr c.right.cache ∧ row 7 = optPtr p ∧ row 2 = optPtr q
  top : root ∈ h
  prev : Live h p
  next : Live h q
  points : c.left.cache ∈ h ∧ c.right.cache ∈ h
  distinct : c.ids.Nodup

def load : Micro := .seqList [.read 9 0 10,.read 9 1 11,.read 9 7 12,.read 9 2 13]
def previous (d : Bool) : Micro := .ifEq 12 8 (.write 2 (cutHeadField d) 13) (.write 12 2 13)
def following : Micro := .ifEq 13 8 .skip (.write 13 7 12)
def free : Micro := .seqList [.free 9,.free 10,.free 11]
def release (d : Bool) : Micro := .seqList [load,previous d,following,free]

def loaded (s : Mem) (c : Cut) (p q : Option ℕ) :=
  (((s.put 10 (.ptr c.left.cache)).put 11 (.ptr c.right.cache)).put 12 (optPtr p)).put 13 (optPtr q)

theorem release_exec (d : Bool) (a : Remove s.heap root c p q) (cut : s.reg 9 = .ptr c.addr)
    (rootReg : s.reg 2 = .ptr root) (nil : s.reg 8 = .nil) :
    (release d).exec s =
      some ⟨(loaded s c p q).reg,unlinkedCut s.heap root d c p q⟩ := by
  obtain ⟨_,rd,k0,k1,k7,k2⟩ := a.header
  let u := loaded s c p q
  have start : load.exec s = some u := by
    simp +decide [load,Step.seqList,Step.exec,u,loaded,Store.put,cut,rd,k0,k1,k7,k2]
  let g := bypassCut s.heap root d p q
  let v : Mem := ⟨u.reg,g⟩
  have one : (previous d).exec u = some v := by
    cases p with
    | none =>
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp a.top
      simp +decide [previous,Step.exec,u,v,loaded,Store.put,nil,rootReg,g,bypassCut,updField,lk,optPtr]
    | some i =>
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.prev i rfl))
      simp +decide [previous,Step.exec,u,v,loaded,Store.put,nil,g,bypassCut,updField,lk,optPtr]
  have dom : g.keys = s.heap.keys := by unfold g bypassCut;cases p <;> simp
  let k := updField g q 7 (optPtr p)
  let w : Mem := ⟨u.reg,k⟩
  have two : following.exec v = some w := by
    have y : v.reg 13 = optPtr q := rfl
    have n : v.reg 8 = .nil := nil
    have x : v.reg 12 = optPtr p := rfl
    have heap : v.heap = g := rfl
    cases eq : q with
    | none =>
      simp [following,Step.exec,n,y,eq,optPtr]
      simp only [w,k,eq,updField]
      rfl
    | some i =>
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (show i ∈ g by
        rw [←Finmap.mem_keys,dom];exact a.next i eq)
      simp [following,Step.exec,y,n,eq,heap,x,lk,optPtr]
      simp [w,k,eq,updField,lk];exact ⟨rfl,rfl⟩
  have keys : k.keys = s.heap.keys := (updField_keys ..).trans dom
  have live : c.addr ∈ k := by
    rw [←Finmap.mem_keys,keys,Finmap.mem_keys];exact Finmap.mem_of_lookup_eq_some rd
  have nd := a.distinct
  simp [Cut.ids] at nd
  have left : c.left.cache ∈ k.erase c.addr := by
    rw [←Finmap.mem_keys,Finmap.keys_erase,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.1.1,Finmap.mem_keys.mpr a.points.1⟩
  have right : c.right.cache ∈ (k.erase c.addr).erase c.left.cache := by
    rw [←Finmap.mem_keys,Finmap.keys_erase,Finmap.keys_erase,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.2,Finset.mem_erase.mpr ⟨Ne.symm nd.1.2,
      Finmap.mem_keys.mpr a.points.2⟩⟩
  have three : free.exec w = some ⟨u.reg,unlinkedCut s.heap root d c p q⟩ := by
    have h9 : w.reg 9 = .ptr c.addr := cut
    have h10 : w.reg 10 = .ptr c.left.cache := rfl
    have h11 : w.reg 11 = .ptr c.right.cache := rfl
    have same : w.heap = k := rfl
    simp [free,Step.seqList,Step.exec,h9,h10,h11,same,live,left,right]
    exact ⟨rfl,rfl⟩
  simp only [release,Step.seqList]
  rw [Step.exec,start,Option.bind_some,Step.exec,one,Option.bind_some,
    Step.exec,two,Option.bind_some,three]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
