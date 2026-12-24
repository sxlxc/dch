module
public import DCH.Unified.Merger.PhysMergerFinal.Recall
import Mathlib.Tactic

/-! Reading a historical equality uses one step along the stationary
lane. For each outer cache key, compare it with the saved key before
any read of the coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Fetch
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open FingerTree24Mut (Step)
open scoped Classical

abbrev Mem := Store 11 10
abbrev Code := Routine 11 10
variable {s : Mem} {z : SiteData} {l r : Loc} {line : Line} {east : Bool}
  {old fresh : ℕ}

def read (east : Bool) : Step 11 10 := .seqList [
  .read 0 (if east then 3 else 2) 3,
  .read 3 4 4, .read 4 (if east then 1 else 3) 5,
  .read 4 2 (if east then 6 else 7), .read 5 2 (if east then 7 else 6),
  .read 3 2 10, .read 10 0 8, .read 10 1 9]

def redirect (i : Fin 11) : Code := ifEq i 1 (rCopy 2 i) (.skip _ _)
def machine (east : Bool) : Code :=
  .seq 0 ((read east).toRoutine 0) (.seq 0 (redirect 8) (redirect 9))

def moved (old fresh : ℕ) (v : Loc) : Loc :=
  {v with cache := if v.cache = old then fresh else v.cache}

def query (old fresh : ℕ) (l r : Loc) (line : Line) : Exact.Query :=
  ⟨l,r,moved old fresh line.a,moved old fresh line.b⟩

def Loaded (s : Mem) (q : Exact.Query) :=
  s.reg 6 = .ptr q.a.cache ∧ s.reg 7 = .ptr q.b.cache ∧
  s.reg 8 = .ptr q.c.cache ∧ s.reg 9 = .ptr q.d.cache

structure Input (h : Heap) (z : SiteData) (east : Bool) (l r : Loc) (line : Line) : Prop where
  site : ∃ row, h.lookup z.addr = some row ∧
    row (if east then 3 else 2) = .ptr (if east then z.hi else z.lo).addr
  desc : ∃ row, h.lookup (if east then z.hi else z.lo).addr = some row ∧
    row 4 = .ptr (if east then l else r).addr ∧ row 2 = .ptr line.addr
  left : ∃ row, h.lookup l.addr = some row ∧ row 1 = .ptr r.addr ∧ row 2 = .ptr l.cache
  right : ∃ row, h.lookup r.addr = some row ∧ row 3 = .ptr l.addr ∧ row 2 = .ptr r.cache
  stored : h.lookup line.addr = some (lineRow line)

theorem Input.mono {h g : Heap} (a : Input h z east l r line)
    (inc : CertRefine.Seed.Contains h g) : Input g z east l r line := by
  obtain ⟨⟨_,site,u⟩,⟨_,desc,v⟩,⟨_,left,w⟩,⟨_,right,y⟩,row⟩ := a
  exact ⟨⟨_,inc _ _ site,u⟩,⟨_,inc _ _ desc,v⟩,⟨_,inc _ _ left,w⟩,
    ⟨_,inc _ _ right,y⟩,inc _ _ row⟩

private theorem read_runs (input : Input s.heap z east l r line) (head : s.reg 0 = .ptr z.addr) :
    ∃ t, ((read east).toRoutine 0).Runs s t 15 s.size ∧ t.heap = s.heap ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ Loaded t ⟨l,r,line.a,line.b⟩ := by
  obtain ⟨⟨a,site,pos⟩,⟨d,desc,vertex,edge⟩,⟨u,left,n,lc⟩,⟨v,right,p,rc⟩,lineRowEq⟩ := input
  let t := ((((s.put 3 (.ptr (if east then z.hi else z.lo).addr)).put
    4 (.ptr (if east then l else r).addr)).put 5 (.ptr (if east then r else l).addr)).put
    (if east then 6 else 7) (.ptr (if east then l else r).cache)).put
    (if east then 7 else 6) (.ptr (if east then r else l).cache)
  let q := ((t.put 10 (.ptr line.addr)).put 8 (.ptr line.a.cache)).put 9 (.ptr line.b.cache)
  refine ⟨q,?_,rfl,?_⟩
  · have go : (read east).exec s = some q := by
      cases east
      · change s.heap.lookup z.lo.addr = some d at desc
        simp only [Bool.false_eq_true,↓reduceIte] at pos vertex
        simp +decide [read,Step.seqList,Step.exec,Store.put,q,t,head,site,pos,desc,
          vertex,edge,left,lc,right,p,rc,lineRowEq,lineRow]
      · change s.heap.lookup z.hi.addr = some d at desc
        simp only [↓reduceIte] at pos vertex
        simp +decide [read,Step.seqList,Step.exec,Store.put,q,t,head,site,pos,desc,
          vertex,edge,left,n,lc,right,rc,lineRowEq,lineRow]
    exact (Step.sound _ 0 go).1
  cases east <;> simp +decide [Loaded,q,t,Store.put]

private theorem resolve {v : Loc} {i : Fin 11} (arg : s.reg i = .ptr v.cache)
    (key : s.reg 1 = .ptr old) (copy : s.reg 2 = .ptr fresh) :
    (redirect i).Runs s (s.put i (.ptr (moved old fresh v).cache)) 2 s.size := by
  by_cases hit : v.cache = old
  · have same := arg.trans ((congrArg Word.ptr hit).trans key.symm)
    have run := rCopy_runs s 2 i
    rw [copy] at run
    simp only [moved,hit,↓reduceIte]
    exact (ifEq_true (Q:=.skip _ _) same run).mono le_rfl (max_le le_rfl le_rfl)
  have diff : s.reg i ≠ s.reg 1 := by rw [arg,key];exact mt Word.ptr.inj hit
  have eq : s.put i (.ptr v.cache) = s := by rw [←arg]; simp [Store.put]
  simp only [moved,hit,↓reduceIte,eq]
  exact (ifEq_false (P:=rCopy 2 i) diff (Routine.skip_runs s)).mono (by decide) (max_le le_rfl le_rfl)

theorem runs (input : Input s.heap z east l r line) (head : s.reg 0 = .ptr z.addr)
    (key : s.reg 1 = .ptr old) (copy : s.reg 2 = .ptr fresh) :
    ∃ t, (machine east).Runs s t 21 s.size ∧ t.heap = s.heap ∧
      Loaded t (query old fresh l r line) := by
  obtain ⟨t,go,hp,k,c,left,right,a,b⟩ := read_runs input head
  let u := t.put 8 (.ptr (moved old fresh line.a).cache)
  have first := resolve (v:=line.a) a (k.trans key) (c.trans copy)
  have second := resolve (s:=u) (i:=9) (v:=line.b) (old:=old) (fresh:=fresh)
    (by simp +decide [u,Store.put,b]) (by simp +decide [u,Store.put,k,key])
    (by simp +decide [u,Store.put,c,copy])
  have cap : t.size = s.size := by simp only [Store.size,hp]
  refine ⟨_,(Routine.seq_runs 0 go (Routine.seq_runs 0 first second)).mono le_rfl
    (max_le le_rfl (max_le cap.le cap.le)),hp,?_⟩
  simp +decide [Loaded,query,u,Store.put,left,right]

end DCH.Unified.Merger.PhysMergerFinal.Start.Fetch
