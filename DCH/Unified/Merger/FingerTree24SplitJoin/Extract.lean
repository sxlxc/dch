module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Pull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def signalSide (side : Bool) : Step R 10 := if side then .copy rItem reg4 else .clear reg4

def selectRim (side : Bool) := Routine.seq rGuard (pull side) ((signalSide side).toRoutine rGuard)

def takeRim : Prog24 := Routine.seq rGuard ((Step.read reg4 prevField reg5).toRoutine rGuard)
  (Routine.branch (.equal reg5 reg4) (selectRim false) (selectRim true))

def wholeStep : Step R 10 := .seq (.clear rItem) (.clear rNull)

def extract : Prog24 :=
  Routine.branch (.equal reg4 rRoot) (wholeStep.toRoutine rGuard) takeRim

/-- A nil separator denotes a whole tree. Otherwise register 4 indicates
whether the pivot is in the left (nil) or right (non-nil) result. -/
def Extracted (items branch : List Item) (q : ℕ) (f : Rows) (s : Store24) : Prop :=
  (s.reg rItem = .nil ∧ s.reg rNull = .nil ∧ items = branch ∧
    ∃ a p, s.heap = a ∪ f ∧ a.Disjoint f ∧ s.reg rRoot = .ptr p ∧ Tree24Model p items q a) ∨
  ∃ xs m ys, Apart xs m ys q f s ∧ items = xs ++ [m] ++ ys ∧
    (if s.reg reg4 = .nil then xs else ys) = branch

theorem signalSide_exec {xs m ys q f s} (ap : Apart xs m ys q f s) (side : Bool) :
    ∃ t, (signalSide side).exec s = some t ∧ Apart xs m ys q f t ∧
      (if t.reg reg4 = .nil then xs else ys) = (if side then ys else xs) := by
  obtain ⟨a,b,c,l,r,p,u,v,hh,dc,db,da,ml,mr,kc,ic,gl,gr,w⟩ := ap.parts
  cases side
  · exact ⟨s.put reg4 .nil,rfl,⟨⟨a,b,c,l,r,p,u,v,hh,dc,db,da,ml,mr,kc,ic,gl,gr,w⟩,
      ap.item,ap.pay,ap.nil,ap.prev⟩,ite_eq_left rfl⟩
  · have ne : (s.put reg4 (s.reg rItem)).reg reg4 ≠ .nil := by
      change s.reg rItem ≠ .nil; rw [ap.item]; simp
    exact ⟨s.put reg4 (s.reg rItem),rfl,⟨⟨a,b,c,l,r,p,u,v,hh,dc,db,da,ml,mr,kc,ic,gl,gr,w⟩,
      ap.item,ap.pay,ap.nil,ap.prev⟩,ite_eq_right ne⟩

theorem extract_runs {h H : ℕ} {g : Reg} {a f : Rows} {t : NTree H} {m : Item}
    (e : Focus t m h) (on : e.onSide)
    (ns : t.NodesStored a t.rootAddr) (nd : t.allAddrs.Nodup)
    (keys : a.keys = t.allAddrs.toFinset) (di : DLLAt a t.allItemAddrs)
    (dl : ∀ i ≤ H, DLLAt a (t.levelAt i)) (df : a.Disjoint f)
    (sort : List.Pairwise (· < ·) (t.inOrder.map Item.key))
    (gr : g rRoot = .ptr t.rootAddr) (gp : g reg4 = .ptr e.sub.rootAddr) :
    ∃ u q k, extract.Runs ⟨g,a ∪ f⟩ u k (a ∪ f).keys.card ∧
      Extracted t.inOrder e.sub.inOrder q f u ∧
      k + C_pot_split * q ≤ C_pot_split * t.credit + pullCost + levelCost * h + 8 := by
  let side := decide (e.ctx.leftLevel h ≠ [])
  have edge : (if side then e.ctx.rightLevel h else e.ctx.leftLevel h) = [] := by
    unfold side; split
    · next hb => exact on.resolve_left (of_decide_eq_true hb)
    · next hb => simpa using hb
  have z := outside_empty _ _ edge
  let x : Edge side t h := ⟨e.ctx,e.sub,e.plug,z.1,fun i _ => z.2 i⟩
  have test : g reg4 = g rRoot ↔ h = H := by rw [gp,gr,Word.ptr.injEq]; exact x.root_iff nd
  let s : Store24 := ⟨g,a ∪ f⟩
  by_cases eq : h = H
  · subst h
    have w := (wholeStep.sound rGuard (s := s) (Step.exec_seq (Step.exec_clear _ _) (Step.exec_clear _ _))).1
    have first := Routine.branch_runs (c := .equal reg4 rRoot) (P := wholeStep.toRoutine rGuard)
      (Q := takeRim) (b := true) (by simp [s,Comparison.target,test]) w
    refine ⟨_,t.credit,_,first.mono le_rfl ?_,.inl ⟨rfl,rfl,congrArg NTree.inOrder x.top.symm,
      a,_,rfl,df,gr,H,t,rfl,rfl,nd,sort,keys,ns,di,dl,rfl⟩,?_⟩
    · change max s.size (s.size + 0) ≤ s.size; omega
    · have co : wholeStep.cost = 3 := rfl
      rw [co]; omega
  obtain ⟨row,hl,_,prev,_⟩ := e.row ns dl nd
  let v := s.put reg5 (row prevField)
  have rd := Step.exec_read reg4 prevField reg5 (s := s) gp (lookup_union_owned hl)
  have test' : (Comparison.equal reg5 reg4).target v = some (!side) := by
    have eq' : v.reg reg5 = v.reg reg4 ↔ e.ctx.leftLevel h = [] := by
      change row prevField = g reg4 ↔ _
      rw [gp,prev]
    simp [Comparison.target,side,eq']
  obtain ⟨u,q,k,xs,n,ys,run,ap,ord,piece,cost⟩ := x.pull_runs (g := v.reg)
    (lt_of_le_of_ne e.ctx.height_le eq) ns nd keys di dl df sort gr gp
  obtain ⟨y,ex,ap',mark⟩ := signalSide_exec ap side
  have sel := Routine.seq_runs rGuard run ((signalSide side).sound rGuard ex).1
  have same : (if !side then selectRim false else selectRim true) = selectRim side := by
    cases he : side <;> rfl
  have b := Routine.branch_runs (P := selectRim false) (Q := selectRim true) test'
    (same.symm ▸ (show (selectRim side).Runs v y _ _ from sel))
  have take := Routine.seq_runs rGuard ((Step.read reg4 prevField reg5).sound rGuard rd).1 b
  have all := Routine.branch_runs (c := .equal reg4 rRoot) (P := wholeStep.toRoutine rGuard)
    (Q := takeRim) (b := false) (by simp [s,Comparison.target,test,eq]) take
  refine ⟨y,q,_,all.mono le_rfl ?_,.inr ⟨_,_,_,ap',ord,mark.trans piece⟩,?_⟩
  · have az : (signalSide side).allocs = 0 := by unfold signalSide; split <;> rfl
    have le := run.output_size
    simp [az,v,s,Store.put,Store.size,Step.allocs] at le ⊢
    exact le
  · have co : (signalSide side).cost = 1 := by unfold signalSide; split <;> rfl
    rw [co]; change 1 + 1 + (k + 1 + 1 + 1) + 1 + _ ≤ _
    omega
