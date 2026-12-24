module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BatchRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def finishLeaf := Routine.seq gReg ((closeItems.toRoutine rGuard).bank 4) placeItems
def inside := Routine.seq gReg (disassemble.bank 4) finishLeaf
def leafCost := closeItems.cost + 1 + placeCost
def insideCost := innerCost * 3 + 14 + leafCost

variable {s : Mem} {a f : Rows} {l r : Wing} {v : NTree 0} {m : Item} {pre suf : List Item}

theorem finishLeaf_runs (bot : Bottom l v r m a) (io : Cursor l v r m s.base.reg)
    (eq : contents l v r = pre ++ m :: suf) (hh : s.heap = a ∪ f) (df : a.Disjoint f) :
    ∃ t q k, finishLeaf.Runs s t k (f.keys.card + 2*(pre.length + (m :: suf).length) + 2) ∧
      Divided pre (m :: suf) q f t ∧ Preserved s t ∧
      k + C_pot_split * q ≤ C_pot_split * (credits l v r) + leafCost := by
  obtain ⟨xs,ys,ord,rfl,rfl⟩ := bot.pieces eq
  obtain ⟨b,g,ex,cl,io'⟩ := closeItems_exec bot io df
  have start : s.base = ⟨s.base.reg,a ∪ f⟩ := by rw [← hh]; rfl
  rw [← start] at ex
  obtain ⟨u,run,hu,gu,save⟩ := bankRun (closeItems.sound rGuard ex).1
  have reg : u.base.reg = g := funext gu
  rw [← reg] at io'
  obtain ⟨row,x,y,eb,dh,dx,bl,br⟩ := bot.pack ord cl
  have db := cl.disj
  rw [eb,Finmap.disjoint_union_left,Finmap.disjoint_union_left] at db
  have dis := (Finmap.disjoint_union_right ..).mpr ⟨dx,db.2.1⟩
  have n : v.addr ∉ x ∪ (y ∪ f) := by
    rw [← Finmap.union_assoc]
    exact ((Finmap.disjoint_union_right ..).mpr ⟨dh,db.1⟩) _ (cell_mem.mpr rfl)
  change u.heap = b ∪ f at hu
  rw [eb,Finmap.union_assoc,Finmap.union_assoc] at hu
  have sort := bot.owned.sorted
  rw [forest_items,eq,List.map_append,List.pairwise_append] at sort
  obtain ⟨t,q,k,tail,d,pr,cost⟩ := placeItems_runs hu n dis db.2.2 bl br ord io' sort.1 sort.2.1
  have full := Routine.seq_runs gReg run tail
  refine ⟨t,q,_,full.mono le_rfl (max_le ?_ le_rfl),d,
    ⟨pr.a.trans (save 24 (by decide)),pr.b.trans (save 25 (by decide)),
      pr.c.trans (save 26 (by decide)),pr.d.trans (save 27 (by decide))⟩,?_⟩
  · have le := Active.card (v := v) (l := l) (r := r) (m := m) bot df
    rw [eq,splitPeak,List.length_append] at le
    have az : closeItems.allocs = 0 := rfl
    rw [az]; change (s.heap.keys.card + 0) ≤ _
    rw [hh]; omega
  · unfold leafCost; omega

theorem inside_runs {p phi : ℕ} (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (df : a.Disjoint f)
    (gr : s.reg srcRoot = .ptr p) (gp : s.reg srcItem = .ptr m.addr) :
    ∃ t q k, inside.Runs s t k (f.keys.card + 2*(pre.length + (m :: suf).length) + 2) ∧
      Divided pre (m :: suf) q f t ∧ Preserved s t ∧
      k + C_pot_split * q ≤ C_pot_split * phi + insideCost * (1 + Nat.log 2 ((pre ++ m :: suf).length + 1)) := by
  obtain ⟨h,v,rfl,ord,nd,sort,keys,ns,di,dl,rfl⟩ := hm
  obtain ⟨leaf,x,y,b,g,k,run,db,bot,cur,eq,cost⟩ := disassemble_runs (g := s.base.reg)
    (m := m) ns nd keys di dl (by rw [ord]; exact sort) (by rw [ord]; simp) df gr gp
  have start : s.base = ⟨s.base.reg,a ∪ f⟩ := by rw [← hh]; rfl
  rw [← start,ord,splitPeak,List.length_append] at run
  obtain ⟨u,bank,hu,gu,save⟩ := bankRun run
  have reg : u.base.reg = g := funext gu
  rw [← reg] at cur
  obtain ⟨t,q,j,tail,d,pr,work⟩ := finishLeaf_runs bot cur (eq.trans ord) hu db
  have full := Routine.seq_runs gReg bank tail
  refine ⟨t,q,_,full.mono le_rfl (by omega),d,
    ⟨pr.a.trans (save 24 (by decide)),pr.b.trans (save 25 (by decide)),
      pr.c.trans (save 26 (by decide)),pr.d.trans (save 27 (by decide))⟩,?_⟩
  have le : h ≤ Nat.log 2 ((pre ++ m :: suf).length + 1) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [← ord]; have := v.inOrder_length_ge; rw [pow_succ] at this; omega
  have pay := Nat.mul_le_mul_left (innerCost*3) le
  unfold insideCost
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,← Nat.mul_assoc] at cost ⊢
  omega
