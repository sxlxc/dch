module

public import DCH.Unified.Merger.DirectLinks.Focus
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h f : Rows 10} {root : ℕ} {xs ys : List Site} {s : State} {p : Point}

def selectSide (side : Bool) : Step regs 10 := .seqList [
  .read 0 2 2,.read 2 2 3,.const (Seed.label side).code 4,
  .ifEq 3 4 (.copy 0 19) (.read 0 4 19),
  .copy 0 16,.copy 1 17,.read 9 0 18,.read 18 0 18,.read 18 0 18]

def capture : Step regs 10 := .seqList [
  .read 19 4 20,.read 19 3 21,.read 19 1 22,.read 19 5 23,.read 19 6 24,
  .read 19 7 25,.read 0 8 26,.read 0 9 27,.read 23 3 28,.read 23 4 29,.copy 23 0]

structure Selected (s t : State) (root : ℕ) (a : Site) : Prop where
  cur : t.reg 19 = .ptr a.addr
  pubAddr : t.reg 16 = s.reg 0
  packet : t.reg 17 = s.reg 1
  core : t.reg 18 = .ptr root
  rootPtr : t.reg 9 = s.reg 9
  zero : t.reg 0 = s.reg 0
  one : t.reg 1 = s.reg 1
  heap : t.heap = s.heap

theorem unique {zs : List Site} (legal : I.Legal) (eq : zs.map Site.point = I.side side)
    {a b : Site} (ma : a ∈ zs) (mb : b ∈ zs) (e : a.point = b.point) : a = b := by
  have nd : (zs.map Site.point).Nodup := by
    rw [eq]
    exact (BaseChain.of_canonical (legal.side_canonical side)).increasing.imp
      (fun lt same => lt.ne (congrArg Prod.fst same))
  exact List.inj_on_of_nodup_map nd ma mb e

theorem View.select_runs (v : View d dir I loc side h root xs ys)
    (path : MergerReplaceCycle.Shared.Route h dir root) (legal : I.Legal)
    (present : p ∈ I.side side) (vis : p ∈ I.visible) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p)) :
    ∃ a t, a ∈ xs ∧ a.point = p ∧ (selectSide side |>.toRoutine 8).Runs s t 18 s.size ∧
      Selected s t root a := by
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp (v.left.symm ▸ present : p ∈ xs.map Site.point)
  obtain ⟨b,k,eq,addr⟩ := v.published a.point vis
  obtain ⟨r,u,l,_,c,rd,_⟩ := v.rows b k
  obtain ⟨i,j,x,y,z,lx,ix,ly,iy,lz,iz⟩ := path
  have inc : Seed.Contains h s.heap := fun _ _ lk => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have ptr : s.reg 0 = .ptr b.addr := by rw [cur,addr]
  let t := ((((((((s.put 2 (.ptr b.cache)).put 3 (u 2)).put 4 (.scalar (Seed.label side).code)).put
    19 (.ptr a.addr)).put 16 (s.reg 0)).put 17 (s.reg 1)).put 18 (.ptr i)).put 18
    (.ptr j)).put 18 (.ptr root)
  have ev : (selectSide side).exec s = some t := by
    rcases List.mem_append.mp k with hit|hit
    · have tag := v.tag b hit
      rw [at_read rd] at tag
      have e := unique legal v.left hit m eq
      subst b
      simp +decide [selectSide,Step.seqList,Step.exec,t,Store.put,ptr,inc _ _ l,c,
        inc _ _ rd,tag,top,inc _ _ lx,ix,inc _ _ ly,iy,inc _ _ lz,iz]
    have tag := v.otherTag b hit
    rw [at_read rd] at tag
    have diff : (Seed.label (!side)).code ≠ (Seed.label side).code := by cases side <;> decide
    have twin : r 4 = .ptr a.addr := by
      rcases (v.y.2 b hit).1 with ⟨_,n⟩|⟨q,hq,e,w⟩
      · exact (n (List.mem_map.mpr ⟨a,m,eq.symm⟩)).elim
      rw [at_read l,unique legal v.left hq m (e.trans eq)] at w
      exact w
    simp +decide [selectSide,Step.seqList,Step.exec,t,Store.put,ptr,inc _ _ l,c,
      inc _ _ rd,tag,diff,twin,top,inc _ _ lx,ix,inc _ _ ly,iy,inc _ _ lz,iz]
  exact ⟨a,t,m,rfl,(Step.sound _ _ ev).1.mono (by cases side <;> decide) le_rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end DCH.Unified.Merger.DirectLinks
