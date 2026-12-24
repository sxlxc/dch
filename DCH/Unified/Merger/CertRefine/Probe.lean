module

public import DCH.Unified.Merger.CertRefine.Contract
public import DCH.Unified.Merger.CertRefine.Agreement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame SymbolicApply PerturbCmp
open FingerTree24Mut (Step)
open SplitterIO Color
open scoped Classical

private theorem liftPoint {h k : Rows 10} {a p} (inc : ∀ j r, h.lookup j = some r → k.lookup j = some r)
    (rd : TaggedPointRow h a p) : TaggedPointRow k a p := by
  obtain ⟨r,l,rest⟩ := rd
  exact ⟨r,inc _ _ l,rest⟩

private theorem liftLine {h k : Rows 10} {a p v w}
    (inc : ∀ j r, h.lookup j = some r → k.lookup j = some r)
    (rd : ShortcutRow h a p v w) : ShortcutRow k a p v w := by
  obtain ⟨r,b,c,l,x,y,u,z,s,t⟩ := rd
  exact ⟨r,b,c,inc _ _ l,x,y,u,z,liftPoint inc s,liftPoint inc t⟩

theorem colorOracleRoutine_oracle {f : Rows 10} {r b : ℕ} {red blue : SymShortcut}
    {pr nr pb nb : Word} (left : ShortcutRow f r red pr nr) (right : ShortcutRow f b blue pb nb)
    {xs : Entries} {c : ProtectedColoring xs.length}
    (items : ∀ i : Fin xs.length, ∃ a p, xs[i].2 = .ptr a ∧ TaggedPointRow f a p ∧
      c.inspect (i.val+1) = (strictlyAbove p red,strictlyAbove p blue)) :
    Oracle colorOracleRoutine (2 * Color.clock + 1) f (.ptr r) (.ptr b) xs c := by
  intro i s a inc l h cur pay
  obtain ⟨cache,p,eq,pt,bits⟩ := items i
  rw [eq] at pay
  rw [bits]
  exact colorOracleRoutine_runs s cur pay (liftPoint inc pt)
    ⟨r,pr,nr,l,liftLine inc left⟩ ⟨b,pb,nb,h,liftLine inc right⟩

namespace Probe

/-- Cached answers for one fixed coloring. The payload identifies the
tagged point, so this relation survives relocation of the tree item. -/
def Cached (test : Word → Bool × Bool) (h : Rows 10) (item x : Word) : Prop :=
  ∃ i a r, item = .ptr i ∧ x = .ptr a ∧ Splitter.Points h item x ∧ h.lookup a = some r ∧
    r 5 = Splitter.bitWord (test x).1 ∧ r 6 = Splitter.bitWord (test x).2

def readBits : Splitter.Micro := .seqList [.read 1 9 2,.read 2 6 3,.read 2 5 2]

def cachedColorRoutine := readBits.toRoutine 27

theorem cachedColorRoutine_runs (test : Word → Bool × Bool) :
    Splitter.ReadsColor (Cached test) cachedColorRoutine test 5 := by
  intro s x ok
  obtain ⟨i,a,r,cur,rfl,pt,lk,b,c⟩ := ok
  rw [cur] at pt
  obtain ⟨v,l,pay⟩ := pt
  change v 9 = .ptr a at pay
  let t := ((s.put 2 (.ptr a)).put 3 (r 6)).put 2 (r 5)
  have ev : readBits.exec s = some t := by
    simp +decide [readBits,Step.seqList,Step.exec,Store.put,cur,l,pay,lk,t]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,by simp [t,Store.put,b],by simp +decide [t,Store.put,c],?_⟩
  intro j m
  have two : j ≠ 2 := by omega
  have three : j ≠ 3 := by omega
  simp [t,Store.put,two,three]

def save : Step R 10 :=
  .seqList [.read (port 1) 9 (port 6),.write (port 6) 5 (port 2),.write (port 6) 6 (port 3)]

def refreshRoutine := Routine.seq (port 0) colorOracleRoutine (save.toRoutine (port 0))

/-- Update the two scalar bits when a line changes. No heap allocation
or write to the point, tag, owner, successor, or tree fields is needed. -/
theorem refreshRoutine_runs (s : State) {item cache : ℕ} {p : TaggedPoint}
    {red blue : SymShortcut} (cur : s.reg (port 1) = .ptr item)
    (payload : Splitter.Points s.heap (.ptr item) (.ptr cache))
    (pt : TaggedPointRow s.heap cache p) (r : Stored s 4 red) (b : Stored s 5 blue)
    (test : Word → Bool × Bool)
    (bits : test (.ptr cache) = (strictlyAbove p red,strictlyAbove p blue)) :
    ∃ t, refreshRoutine.Runs s t (2 * Color.clock + 7) s.size ∧
      Cached test t.heap (t.reg (port 1)) (.ptr cache) ∧ TaggedPointRow t.heap cache p ∧
      t.heap.keys = s.heap.keys ∧
      (∀ i, i ≠ cache → t.heap.lookup i = s.heap.lookup i) ∧
      ∀ v, s.heap.lookup cache = some v → ∃ w, t.heap.lookup cache = some w ∧
        ∀ j : Fin 10, j ≠ 5 → j ≠ 6 → w j = v j := by
  obtain ⟨u,go,eq,rr,bb,keep⟩ := colorOracleRoutine_runs s cur payload pt r b
  obtain ⟨v,l,pay⟩ := payload
  change v 9 = .ptr cache at pay
  obtain ⟨row,lk,x,y,z⟩ := pt
  have cp := (keep 1 (by decide) (by decide)).trans cur
  let w := Function.update (Function.update row (5 : Fin 10) (u.reg (port 2))) 6 (u.reg (port 3))
  let t : State := ⟨(u.put (port 6) (.ptr cache)).reg,s.heap.insert cache w⟩
  have ev : save.exec u = some t := by
    have d : port 2 ≠ port 6 := by simp [port]
    have e : port 3 ≠ port 6 := by simp [port]
    simp [save,Step.exec,Step.seqList,Store.put,cp,eq,l,pay,lk,t,w,d,e]
  have run : (save.toRoutine (port 0)).Runs u t 5 u.size := (Step.sound _ _ ev).1
  have sz : u.size = s.size := by rw [Store.size,eq]; rfl
  have tcur : t.reg (port 1) = .ptr item := by simpa [t,Store.put,port] using cp
  have tw : t.heap.lookup cache = some w := Finmap.lookup_insert ..
  refine ⟨t,(Routine.seq_runs _ go run).mono (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · rw [tcur]
    refine ⟨item,cache,w,rfl,rfl,?_,tw,by simp [w,rr,bits],by simp [w,bb,bits]⟩
    by_cases e : item = cache
    · subst item
      obtain rfl := Option.some.inj (lk.symm.trans l)
      exact ⟨w,tw,by change w 9 = _; simp [w,pay]⟩
    exact ⟨v,(Finmap.lookup_insert_of_ne _ e).trans l,pay⟩
  · exact ⟨w,tw,by simp [w,x],by simp [w,y],by simp [w,z]⟩
  · change (s.heap.insert cache w).keys = _
    rw [DCH.Unified.JoinDelete.keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)]
  · exact fun _ e => Finmap.lookup_insert_of_ne _ e
  intro v hv
  obtain rfl := Option.some.inj (lk.symm.trans hv)
  exact ⟨w,tw,fun j h k => by simp [w,h,k]⟩

end Probe
end DCH.Unified.Merger.CertRefine
