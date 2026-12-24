module

public import DCH.Unified.Merger.FingerTree24SplitJoin.LeafEnds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def readNeighbors : Step R 10 :=
  .seq (.read reg5 nextField reg9) (.ifEq rKey rNull (.clear rPay) (.read reg6 prevField rPay))

def closeItems : Step R 10 :=
  Step.seqList [readEnds,readNeighbors,acrossStep false,.copy reg5 reg10,.copy reg6 reg5,acrossStep true]

variable {a b f : Rows} {l r : Wing} {v : NTree 0} {m : Item} {g : Reg}
  {xs ys zs : List ℕ} {x y : ℕ}

theorem nextOfLast (dl : DLLAt a (xs ++ ys)) (last : xs.getLast? = some x) :
    ∃ row, a.lookup x = some row ∧ row nextField = optPtr ys.head? := by
  cases ys with
  | cons y ys => exact (flank_links dl last rfl).1
  | nil =>
    rw [List.append_nil] at dl
    have i := List.length_pos_of_mem (List.mem_of_getLast? last)
    have le : xs.length-1 < xs.length := by omega
    obtain ⟨row,hl,_,hn⟩ := dl _ le
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem le] at last
    rw [Option.some.inj last] at hl
    rw [Nat.sub_add_cancel i,List.getElem?_eq_none le_rfl] at hn
    exact ⟨row,hl,hn⟩

structure ItemCuts (a b f : Rows) (xs ys zs : List ℕ) : Prop where
  disj : b.Disjoint f
  keys : b.keys = a.keys
  structural : ∀ i, AgreeStruct a b i
  other : ∀ i, i ∉ xs ++ ys ++ zs → b.lookup i = a.lookup i
  left : DLLAt b xs
  mid : DLLAt b ys
  right : DLLAt b zs

structure AtLeaf (l : Wing) (v : NTree 0) (r : Wing) (m : Item) (g : Reg) : Prop where
  root : g rRoot = .ptr v.addr
  pivot : g rItem = .ptr m.addr
  left : g rKey = l.root
  lep : g rPay = endWord true l.body
  right : g reg4 = r.root
  rep : g reg9 = endWord false r.body
  first : g reg6 = endWord false (loose l v r)
  last : g reg10 = endWord true (loose l v r)

theorem readNeighbors_exec (dl : DLLAt a (l.body.map Item.addr ++ ys ++ zs))
    (fst : ys.head? = some x) (lst : ys.getLast? = some y)
    (gi : g reg6 = .ptr x) (gj : g reg5 = .ptr y) (gl : g rKey = l.root) (gn : g rNull = .nil) :
    ∃ u, readNeighbors.exec ⟨g,a ∪ f⟩ = some ⟨u,a ∪ f⟩ ∧ u rPay = endWord true l.body ∧
      u reg9 = optPtr zs.head? ∧ ∀ i, i ≠ rPay → i ≠ reg9 → u i = g i := by
  obtain ⟨row,hl,hn⟩ := nextOfLast dl (by rw [List.getLast?_append,lst]; rfl :
    (l.body.map Item.addr ++ ys).getLast? = some y)
  let w := Function.update g reg9 (row nextField)
  have read := Step.exec_read reg5 nextField reg9 (s := ⟨g,a ∪ f⟩) gj (lookup_union_owned hl)
  have wk : w rKey = l.root := gl
  have nil : w rNull = .nil := gn
  cases l with
  | empty =>
    exact ⟨_,Step.exec_seq read (Step.exec_ifEq_true (wk.trans nil.symm) (Step.exec_clear _ _)),
      rfl,hn,fun i h j => by simp [Store.put,h,j]⟩
  | full t n =>
    have ne : ((Wing.full t n).body.map Item.addr) ≠ [] := by simp [Wing.body,t.inOrder_nonempty]
    have last := List.getLast?_eq_getLast_of_ne_nil ne
    rw [List.append_assoc] at dl
    obtain ⟨rx,hx,hp⟩ := (flank_links dl last (by rw [List.head?_append,fst]; rfl :
      (ys ++ zs).head? = some x)).2
    have rd := Step.exec_read reg6 prevField rPay (s := ⟨w,a ∪ f⟩) gi (lookup_union_owned hx)
    refine ⟨_,Step.exec_seq read (Step.exec_ifEq_false (by change w rKey ≠ w rNull; simp [wk,nil,Wing.root]) rd),
      ?_,hn,fun i h j => by simp [w,h,j]⟩
    change rx prevField = optPtr _
    rw [last]; exact hp

theorem closeItems_exec (bot : Bottom l v r m a) (io : Cursor l v r m g) (df : a.Disjoint f) :
    ∃ b u, closeItems.exec ⟨g,a ∪ f⟩ = some ⟨u,b ∪ f⟩ ∧
      ItemCuts a b f (l.body.map Item.addr) ((loose l v r).map Item.addr) (r.body.map Item.addr) ∧
      AtLeaf l v r m u := by
  have nd := (Band.regular bot.owned.nd).items
  have dl := bot.items
  rw [forest_items] at nd
  simp only [loose_order,List.map_append] at nd dl
  have ne : (loose l v r).map Item.addr ≠ [] := by simp [loose_ne]
  have fst := List.head?_eq_some_head ne
  have lst := List.getLast?_eq_getLast_of_ne_nil ne
  obtain ⟨u,e,gi,gj,ku⟩ := readEnds_exec (f := f) bot io
  change u reg6 = optPtr ((loose l v r).map Item.addr).head? at gi
  change u reg5 = optPtr ((loose l v r).map Item.addr).getLast? at gj
  have fi := gi; have la := gj
  rw [fst] at gi; rw [lst] at gj
  obtain ⟨w,h,le,re,kw⟩ := readNeighbors_exec (f := f) dl fst lst gi gj
    ((ku _ (by decide) (by decide)).trans io.left) ((ku _ (by decide) (by decide)).trans io.nil)
  have nil := (kw rNull (by decide) (by decide)).trans ((ku _ (by decide) (by decide)).trans io.nil)
  have last := (kw reg5 (by decide) (by decide)).trans gj
  obtain ⟨c,z,ex,cl,_,nz,_⟩ := across_exec (side := false) (g := w) last nil df
    (by simp only [Bool.false_eq_true,↓reduceIte,List.getLast?_append,lst]; rfl) nd dl
  let y := Function.update z reg10 (z reg5)
  let t := Function.update y reg5 (y reg6)
  have start : t reg5 = _ := (saves_reg (i := reg6) (by decide) ex).trans
    ((kw _ (by decide) (by decide)).trans gi)
  obtain ⟨b,p,ey,cr,_,_,_⟩ := across_exec (side := true) (g := t) start nz cl.disj fst
    (List.nodup_append.mp nd).1 cl.left
  have run : closeItems.exec ⟨g,a ∪ f⟩ = some ⟨p,b ∪ f⟩ :=
    Step.exec_seq e (Step.exec_seq h (Step.exec_seq ex (Step.exec_seq (Step.exec_copy _ _ _)
      (Step.exec_seq (Step.exec_copy _ _ _) ey))))
  have keep (i) (hi : saves i (Step.seq (acrossStep false) (.seq (.copy reg5 reg10)
      (.seq (.copy reg6 reg5) (acrossStep true)))) = true) : p i = w i :=
    saves_reg hi (Step.exec_seq ex (Step.exec_seq (Step.exec_copy _ _ _)
      (Step.exec_seq (Step.exec_copy _ _ _) ey)))
  refine ⟨b,p,run,⟨cr.disj,cr.keys.trans cl.keys,fun i => agreeStruct_trans (cl.fields i) (cr.fields i),
    ?_,cr.left,cr.right,?_⟩,⟨(saves_reg (by decide) run).trans io.root,
      (saves_reg (by decide) run).trans io.pivot,(saves_reg (by decide) run).trans io.left,
      (keep _ (by decide)).trans le,(saves_reg (by decide) run).trans io.right,
      (keep _ (by decide)).trans re,(keep _ (by decide)).trans ((kw _ (by decide) (by decide)).trans fi),
      (saves_reg (i := reg10) (by decide) ey).trans ((saves_reg (i := reg5) (by decide) ex).trans
        ((kw _ (by decide) (by decide)).trans la))⟩⟩
  · intro i hi; exact (cr.other _ fun h => hi (List.mem_append_left _ h)).trans (cl.other _ hi)
  · exact dllAt_of_lookup_eq_on cl.right fun i hi => cr.other _ fun h =>
      (List.nodup_append.mp nd).2.2 _ h _ hi rfl
