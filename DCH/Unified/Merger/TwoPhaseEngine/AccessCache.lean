module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DCH.Merger.Physical.BridgeCode PerturbCmp
open TieBookWrapper (Heap Row Split)
open scoped Classical

open DCH.Unified.JoinDelete (optPtr)
open Shadow
variable {s : Shadow.State} {v : Loc} {n : Option Loc} {l : Line} {high : Bool}

/-- The color oracle reads the three coordinates and the locator link.
The remaining fields can still hold live archive and spine pointers. -/
def Cache (h : Heap) (v : Loc) :=
  ∃ row, h.lookup v.cache = some row ∧ row 0 = cached v 0 ∧ row 1 = cached v 1 ∧
    row 2 = cached v 2 ∧ row 6 = .ptr v.addr

theorem Cache.mono {g h : Heap} (rd : Cache g v) (inc : CertRefine.Seed.Contains g h) :
    Cache h v := by
  obtain ⟨row,lk,data⟩ := rd
  exact ⟨row,inc _ _ lk,data⟩

def Facing (h : Heap) (high : Bool) (v : Loc) (n : Option Loc) :=
  Cache h v ∧ (∃ row, h.lookup v.addr = some row ∧
    row (if high then 3 else 1) = optPtr (n.map Loc.addr)) ∧
  ∀ w ∈ n, Cache h w ∧ ∃ row, h.lookup w.addr = some row ∧ row 2 = .ptr w.cache

def Stored (h : Heap) (l : Line) :=
  h.lookup l.addr = some (lineRow l) ∧ Cache h l.a ∧ Cache h l.b ∧
    Cached h l.hitA ∧ Cached h l.hitB

theorem has_cache {i} (reg : s.reg (arg i) = .ptr v.cache) (lk : Cache s.heap v) :
    Has s i v.point := by
  obtain ⟨row,rd,a,b,c,_⟩ := lk
  exact ⟨_,_,reg,rd,a,b,c⟩

theorem neighbor_exec {a} (cur : s.reg 12 = .ptr a)
    (pay : Splitter.Points s.heap (.ptr a) (.ptr v.cache))
    (face : Facing s.heap high v n) (nil : s.reg 11 = .nil) :
    ∃ u, (neighbor high).exec s = some u ∧ u.heap = s.heap ∧ u.reg 11 = .nil ∧
      u.reg 13 = s.reg 13 ∧ Has u 0 v.point ∧ Holds u 1 (n.map Loc.point) := by
  obtain ⟨row,lk,p⟩ := pay
  change row 9 = .ptr v.cache at p
  obtain ⟨c,⟨r,loc,e⟩,more⟩ := face
  obtain ⟨cr,cl,_,_,_,back⟩ := id c
  let t := ((s.put 0 (.ptr v.cache)).put 15 (.ptr v.addr)).put 1 (optPtr (n.map Loc.addr))
  have go : (ops [.read 12 9 0,.read 0 6 15,.read 15 (if high then 3 else 1) 1] : Shadow.Code).exec s =
      some t := by
    simp +decide [ops,Script.exec,Atom.exec,t,Store.put,cur,lk,p,cl,back,loc,e]
  rw [neighbor,Script.exec,go,Option.bind_some]
  cases n with
  | none =>
    exact ⟨t,by simp +decide [Script.exec,Comparison.target,t,Store.put,nil,optPtr],
      rfl,nil,rfl,has_cache rfl c,rfl⟩
  | some w =>
    obtain ⟨cw,d,rd,ptr⟩ := more w rfl
    exact ⟨t.put 1 (.ptr w.cache),by
      simp +decide [Script.exec,Comparison.target,t,Store.put,nil,optPtr,load,Atom.exec,rd,ptr],
      rfl,nil,rfl,has_cache rfl c,has_cache rfl cw⟩

theorem descriptor_exec (reg : s.reg 13 = .ptr l.addr) (live : Stored s.heap l) :
    ∃ u, descriptor.exec s = some u ∧ u.heap = s.heap ∧ u.reg 11 = s.reg 11 ∧
      u.reg 0 = s.reg 0 ∧ u.reg 1 = s.reg 1 ∧ Has u 2 l.a.point ∧ Has u 3 l.b.point ∧
      Holds u 4 (l.hitA.map Loc.point) ∧ Holds u 5 (l.hitB.map Loc.point) := by
  obtain ⟨lk,ca,cb,cq,cr⟩ := live
  let t := (((s.put 2 (lineRow l 0)).put 3 (lineRow l 1)).put 4 (lineRow l 2)).put 5 (lineRow l 3)
  exact ⟨t,by simp +decide [descriptor,Script.exec,ops,Atom.exec,t,Store.put,reg,lk],
    rfl,rfl,rfl,rfl,has_cache rfl ca,has_cache rfl cb,holds_cache rfl cq,holds_cache rfl cr⟩

end DCH.Unified.Merger.TwoPhaseEngine.Access
