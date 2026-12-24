module
public import DCH.Unified.Merger.TwoPhaseEngine.Station
import Mathlib.Tactic

/-! A side test on two cached vertices. Only the three tagged fields
are read. Shortcut, archive and incident pointers remain untouched. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Scan
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply FingerTree24Mut
open scoped Classical

variable {s : State} {a b : Loc} {q : Exact.Query} {f : Heap}
  {τ : Params} {z : Point} {T : Finset Point} {wall : Bool}

def readPair : Step R_tp 10 := .seqList [
  .copy (high 12) (port 0),.copy (high 13) (port 1),
  .copy (high 6) (port 2),.copy (high 7) (port 3),
  .copy (high 8) (port 4),.copy (high 9) (port 5)]

def checkPair (wall : Bool) : Machine :=
  .seq (port 27) (readPair.toRoutine (port 27))
    (.seq (port 27) (embed (checkCode (Exact.signCode wall true))) (saveSign.toRoutine (port 27)))

def cost (wall : Bool) := 14 + (Exact.signCode wall true).cost

theorem pair_runs (wall : Bool)
    (left : bankRegs s 12 = .ptr a.cache) (right : bankRegs s 13 = .ptr b.cache)
    (ca : TaggedPointRow f a.cache a.point) (cb : TaggedPointRow f b.cache b.point)
    (args : q.loaded s) (ready : q.ready f) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (checkPair wall).Runs s t (cost wall) s.size ∧ t.heap = s.heap ∧
      bankRegs t 14 = Shadow.bit (Shadow.accepts true (Exact.sign wall q a b)) := by
  let v := (s.put (port 0) (.ptr a.cache)).put (port 1) (.ptr b.cache)
  let u := (((v.put (port 2) (.ptr q.a.cache)).put (port 3) (.ptr q.b.cache)).put
    (port 4) (.ptr q.c.cache)).put (port 5) (.ptr q.d.cache)
  obtain ⟨i,j,k,m⟩ := args
  simp only [bankRegs,Fusion.reg_saved] at i j k m left right
  have prep : (readPair.toRoutine (port 27)).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp [readPair,Step.seqList,Step.exec,Store.put,high,apart,u,v,
      left,right,i,j,k,m])).1
  obtain ⟨_,lk,x⟩ := ca
  obtain ⟨_,rk,y⟩ := cb
  have hl : Shadow.Has (base16 (low u)) 0 a.point := ⟨_,_,rfl,sub _ _ lk,x⟩
  have hr : Shadow.Has (base16 (low u)) 1 b.point := ⟨_,_,rfl,sub _ _ rk,y⟩
  obtain ⟨⟨_,sa,fa⟩,⟨_,sb,fb⟩,⟨_,sc,fc⟩,⟨_,sd,fd⟩⟩ := ready
  have ha : Shadow.Has (base16 (low u)) 2 q.a.point := ⟨_,_,rfl,sub _ _ sa,fa⟩
  have hb : Shadow.Has (base16 (low u)) 3 q.b.point := ⟨_,_,rfl,sub _ _ sb,fb⟩
  have hc : Shadow.Has (base16 (low u)) 4 q.c.point := ⟨_,_,rfl,sub _ _ sc,fc⟩
  have hd : Shadow.Has (base16 (low u)) 5 q.d.point := ⟨_,_,rfl,sub _ _ sd,fd⟩
  have ret : Shadow.Returns (Exact.signCode wall true) (base16 (low u))
      (Shadow.accepts true (Exact.sign wall q a b)) := by
    cases wall
    · apply Shadow.check_exec polySideOfMeet (ports:=![0,1,2,3,4,5])
        (ps:=![a.point,b.point,q.a.point,q.b.point,q.c.point,q.d.point])
      intro i;fin_cases i <;> first | exact hl | exact hr | exact ha | exact hb | exact hc | exact hd
    apply Shadow.check_exec polyOrient (ports:=![0,1,4]) (ps:=![a.point,b.point,q.c.point])
    intro i;fin_cases i <;> first | exact hl | exact hr | exact hc
  obtain ⟨y,run,hy,out,_⟩ := check_runs (s:=low u) ret
  obtain ⟨t,call,e,_⟩ := embed_runs (s:=u) run
  let last := t.put (high 14) ((low t).reg 14)
  have copy : (saveSign.toRoutine (port 27)).Runs t last 1 t.size := (Step.sound _ _ rfl).1
  have full := Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) call copy)
  refine ⟨last,full.mono (by unfold cost;omega) (max_le le_rfl (max_le le_rfl call.output_size)),
    (congrArg Store.heap e).trans hy,?_⟩
  rw [show bankRegs last 14 = (low t).reg 14 from Function.update_self ..,e]
  exact out

theorem inversion {t : State}
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (sg : Exact.SideSign wall q τ a b)
    (edge : (⟨a.eval τ,b.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain T))
    (lo : (a.eval τ).1 ≤ z.1) (hi : z.1 < (b.eval τ).1)
    (bit : bankRegs t 14 = Shadow.bit (Shadow.accepts true (Exact.sign wall q a b))) :
    Inversion t z T := by
  have sort := upperChain_increasing T
  have g : Overlay.Graph (edges (UpperChain T))
      (z.1,edgeHeight (a.eval τ) (b.eval τ) z.1) := ⟨_,edge,⟨lo,hi.le⟩,rfl⟩
  obtain ⟨sp,height⟩ := (graph_roof sort _).mp g
  dsimp only at height sp
  have lt := lo.trans_lt hi
  have pos := sub_pos.mpr lt
  have sgn := Exact.sign_iff geo sg
  rw [heightSign lt,height] at sgn
  constructor
  · rw [bit]
    cases e : Exact.sign wall q a b <;> rw [e] at sgn <;>
      simp [Shadow.bit,Shadow.accepts,Perturb.HasSign,mul_pos_iff_of_pos_left pos,sub_pos,pos.ne'] at sgn ⊢
      <;> first | grind | nlinarith
  intro arr valid
  simpa only [arr.vertical_x] using ((graph_roof sort _).mp (arr.vertical_on sort valid sp)).2

end DCH.Unified.Merger.PhysMergerFinal.Start.Scan
