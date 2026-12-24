module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Compact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def orientPiece (side : Bool) : Step R 10 :=
  if side then .copy reg7 rKey else .seq (.copy rRoot rKey) (.copy reg7 rRoot)

def detachPiece (side : Bool) : Step R 10 :=
  Step.seqList [.clear rNull,.read rItem parentField reg5,.seq readHost (shiftHost side),
    compactHost,orientPiece side]

def edgeSplit (side : Bool) : Code :=
  Routine.seq gReg (((detachPiece side).toRoutine rGuard).bank 4) pairedSplit

namespace EdgeGap
variable {h H : ℕ} {side : Bool} {g : Reg} {a f : Rows} (e : EdgeGap side h H)

def first : NTree (if side then H else h) := by
  cases side
  · exact e.piece
  · exact e.outer

def second : NTree (if side then h else H) := by
  cases side
  · exact e.outer
  · exact e.piece

theorem inorder : e.tree.inOrder = sequenceOf e.first e.sep e.second := by
  rw [e.order]; cases side <;> rfl

theorem parts (o : e.Opened a f) (sort : List.Pairwise (· < ·) (e.tree.inOrder.map Item.key)) :
    Cutting e.first e.sep e.second 0 a f := by
  have p : e.tree.allAddrs.Perm (together e.first e.sep e.second) := by
    refine e.perm.trans ?_
    cases side
    · change List.Perm _ (e.piece.allAddrs ++ [e.sep.addr] ++ e.outer.allAddrs)
      rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
    · exact List.Perm.refl _
  refine ⟨o.disj,o.keys.trans ?_,p.nodup_iff.mp o.nd,by rw [← e.inorder]; exact sort,
    ?_,?_,⟨_,o.item⟩,by rw [← e.inorder]; exact o.items,by intro i hi; omega,?_⟩
  · ext i; simp only [List.mem_toFinset]; exact p.mem_iff
  · cases side
    · exact o.branch
    · exact o.rem
  · cases side
    · exact o.rem
    · exact o.branch
  · intro i _
    have lv := o.levels i
    rw [e.levels] at lv
    cases side <;> exact lv

theorem detach (st : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (items : DLLAt a e.tree.allItemAddrs)
    (levels : ∀ i ≤ H, DLLAt a (e.tree.levelAt i)) (df : a.Disjoint f)
    (root : g rRoot = .ptr e.tree.rootAddr) (item : g rItem = .ptr e.sep.addr) :
    ∃ b g', (detachPiece side).exec ⟨g,a ∪ f⟩ = some ⟨g',b ∪ f⟩ ∧ e.Opened b f ∧
      g' rRoot = .ptr e.first.rootAddr ∧ g' rItem = .ptr e.sep.addr ∧
      g' rKey = .ptr e.second.rootAddr ∧ g' rNull = .nil := by
  obtain ⟨row,hl,hp,_⟩ := e.mid st
  let g0 := Function.update g rNull Word.nil
  let g1 := Function.update g0 reg5 (.ptr e.old.addr)
  have rd := Step.exec_read rItem parentField reg5 (s := ⟨g0,a ∪ f⟩) item (lookup_union_owned hl)
  rw [hp] at rd
  obtain ⟨g2,read,ld⟩ := e.load (f := f) (g := g1) (e.stored st).2 root item rfl rfl
  obtain ⟨b,write,op⟩ := e.compact st nd keys items levels df ld
  have eq : g2 rRoot = .ptr e.outer.rootAddr := by
    rw [ld.root,tree,outer,e.ctx.plug_rootAddr,e.ctx.plug_rootAddr,NTree.rootAddr,NTree.rootAddr,e.addr]
  cases side <;> refine ⟨b,_,Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq rd
    (Step.exec_seq read (Step.exec_seq write rfl))),op,?_,ld.item,?_,ld.null⟩
  · exact ld.piece
  · exact eq
  · exact eq
  · exact ld.piece

theorem run {s : Mem} (st : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (items : DLLAt a e.tree.allItemAddrs)
    (levels : ∀ i ≤ H, DLLAt a (e.tree.levelAt i)) (df : a.Disjoint f)
    (sort : List.Pairwise (· < ·) (e.tree.inOrder.map Item.key))
    (hh : s.heap = a ∪ f) (root : s.reg srcRoot = .ptr e.tree.rootAddr)
    (item : s.reg srcItem = .ptr e.sep.addr) :
    ∃ t q k, (edgeSplit side).Runs s t k (max s.size (t.size+1)) ∧
      Divided e.first.inOrder (e.sep :: e.second.inOrder) q f t ∧
      k + C_pot_split * q ≤ C_pot_split * e.tree.credit +
        ((detachPiece side).cost + 1 + 2 * C_pot_split + pairedCost h) := by
  obtain ⟨b,g',ex,o,gl,gm,gr,gn⟩ := e.detach (g := s.base.reg) st nd keys items levels df root item
  have es : s.base = ⟨s.base.reg,a ∪ f⟩ := by rw [← hh]; rfl
  rw [← es] at ex
  obtain ⟨u,run,hu,ug,_⟩ := bankRun ((detachPiece side).sound rGuard ex).1
  obtain ⟨t,q,w,tail,d,cost⟩ := pairedSplit_runs (s := u) (e.parts o sort) hu ((ug _).trans gl)
    ((ug _).trans gm) ((ug _).trans gr) ((ug _).trans gn)
  have full := Routine.seq_runs gReg run tail
  refine ⟨t,q,_,full.mono le_rfl ?_,d,?_⟩
  · have az : (detachPiece side).allocs = 0 := by cases side <;> rfl
    have size := run.output_size
    change u.size ≤ s.size + _ at size
    change max (s.size + _) _ ≤ _
    rw [az] at size ⊢; omega
  · have le := e.ctx.height_le
    have mh : min (if side then H else h) (if side then h else H) = h := by
      cases side <;> simp [min_eq_left (show h ≤ H by omega),min_eq_right (show h ≤ H by omega)]
    rw [mh] at cost
    have cr : e.first.credit + e.second.credit ≤ e.tree.credit + 2 := by
      cases side
      · rw [Nat.add_comm]; exact e.credit
      · exact e.credit
    have bnd := Nat.mul_le_mul_left C_pot_split cr
    rw [Nat.mul_add C_pot_split e.tree.credit,Nat.mul_comm C_pot_split 2] at bnd
    omega

end EdgeGap
