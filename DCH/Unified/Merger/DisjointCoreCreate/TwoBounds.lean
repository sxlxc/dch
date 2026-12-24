module
public import DCH.Unified.Merger.DisjointCoreCreate.Owner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split rightRead)
namespace Bridge

def localCall (m : Micro) : Routine 35 10 := (m.toRoutine 9).bank 19

def bottom (s : Wide) := s.base (R:=16) (K:=19)

theorem local_runs {m : Micro} {s : Wide} {t : Mem} {w n : ℕ}
    (run : (m.toRoutine 9).Runs (bottom s) t w n) :
    ∃ u, (localCall m).Runs s u w n ∧ bottom u = t ∧
      ∀ i : Fin 19, u.reg (Fin.natAdd 16 i) = s.reg (Fin.natAdd 16 i) := by
  have go := (m.toRoutine 9).bank_runs (s.extra (R:=16) (K:=19)) run
  rw [bottom,Store.extend_base] at go
  exact ⟨_,go,Store.base_extend ..,fun i => by simp [Store.extend,Store.extra]⟩

structure Descriptor (d : BoundRec) (a b c : Loc) (h : Heap) : Prop where
  kind : d.kind = .equality
  vertex : d.vertex = a
  read : h.lookup d.addr = some (boundRow d)
  line : ∃ l, d.line = some l ∧ l.a = b ∧ l.b = c ∧ h.lookup l.addr = some (lineRow l) ∧
    h.keys = {l.addr,d.addr} ∧ l.addr ≠ d.addr
  own : bounds.owns (.ptr d.addr) h
  noHit : ∀ l ∈ d.line, l.hitA = none ∧ l.hitB = none ∧ l.route = none

variable {s : Wide} {a u v b : Loc}

theorem descriptor_runs (x : s.reg 0 = .ptr a.addr) (y : s.reg 1 = .ptr v.addr)
    (z : s.reg 2 = .ptr b.addr) (A : cacheLink s.heap a) (V : cacheLink s.heap v)
    (B : cacheLink s.heap b) :
    ∃ t d h, (localCall (makeBound .equality)).Runs s t 25 (s.size+2) ∧
      Split t.heap h s.heap ∧ Descriptor d a v b h ∧ t.reg 0 = .ptr d.addr ∧
      ∀ i : Fin 19, t.reg (Fin.natAdd 16 i) = s.reg (Fin.natAdd 16 i) := by
  obtain ⟨m,i,j,g,go,part,k,ne,lk,rd,cur,own,_⟩ :=
    makeBound_runs .equality (s:=bottom s) x y z A V B
  obtain ⟨t,run,eq,save⟩ := local_runs go
  subst m
  rw [cur] at own
  exact ⟨_,⟨j,.equality,a,some ⟨i,v,b,none,none,none⟩⟩,g,run,part,⟨rfl,rfl,rd,
    ⟨_,rfl,rfl,rfl,lk,k,ne⟩,own,by simp⟩,cur,save⟩

def leftArgs : Step 35 10 := .seqList [.copy 18 0,.copy 20 1,.copy 21 2]
def rightArgs : Step 35 10 := .seqList [.copy 0 23,.copy 21 0,.copy 18 1,.copy 19 2]

def bothBounds : Routine 35 10 :=
  let call := localCall (makeBound .equality)
  .seq 9 (leftArgs.toRoutine 9) (.seq 9 call (.seq 9 (rightArgs.toRoutine 9) call))

theorem bothBounds_runs (A : s.reg 18 = .ptr a.addr) (U : s.reg 19 = .ptr u.addr)
    (V : s.reg 20 = .ptr v.addr) (B : s.reg 21 = .ptr b.addr)
    (ca : cacheLink s.heap a) (cu : cacheLink s.heap u) (cv : cacheLink s.heap v)
    (cb : cacheLink s.heap b) :
    ∃ t lo hi g h, bothBounds.Runs s t 65 (s.size+4) ∧
      Split t.heap h (g ∪ s.heap) ∧ g.Disjoint s.heap ∧
      Descriptor lo a v b g ∧ Descriptor hi b a u h ∧
      t.reg 23 = .ptr lo.addr ∧ t.reg 0 = .ptr hi.addr ∧
      ∀ i : Fin 19, i.val < 7 → t.reg (Fin.natAdd 16 i) = s.reg (Fin.natAdd 16 i) := by
  let y := ((s.put 0 (s.reg 18)).put 1 (s.reg 20)).put 2 (s.reg 21)
  have one : (leftArgs.toRoutine 9).Runs s y 5 s.size := (Step.sound _ _ rfl).1
  obtain ⟨z,lo,g,two,part,desc,cur,save⟩ := descriptor_runs (s:=y) (a:=a) (v:=v) (b:=b)
    (by simp +decide [y,Store.put,A]) (by simp +decide [y,Store.put,V])
    (by simp [y,Store.put,B]) ca cv cb
  let w := (((z.put 23 (z.reg 0)).put 0 (z.reg 21)).put 1 (z.reg 18)).put 2 (z.reg 19)
  have three : (rightArgs.toRoutine 9).Runs z w 7 z.size := (Step.sound _ _ rfl).1
  have link {c} (ok : cacheLink s.heap c) : cacheLink w.heap c := by
    obtain ⟨r,lk,e⟩ := ok
    change cacheLink z.heap c
    rw [part.eq]
    exact ⟨r,rightRead part.sep lk,e⟩
  have sa : z.reg 18 = s.reg 18 := save 2
  have su : z.reg 19 = s.reg 19 := save 3
  have sb : z.reg 21 = s.reg 21 := save 5
  obtain ⟨t,hi,h,four,split,other,ptr,keep⟩ := descriptor_runs (s:=w) (a:=b) (v:=a) (b:=u)
    (by simp +decide [w,Store.put,sb,B]) (by simp +decide [w,Store.put,sa,A])
    (by simp [w,Store.put,su,U]) (link cb) (link ca) (link cu)
  have sz : z.size ≤ s.size+2 := two.output_size
  have size : w.size = z.size := rfl
  have len : y.size = s.size := rfl
  change Split t.heap h z.heap at split
  rw [part.eq] at split
  exact ⟨t,lo,hi,g,h,(Routine.seq_runs 9 one (Routine.seq_runs 9 two
    (Routine.seq_runs 9 three four))).mono le_rfl (by omega),
    split,part.sep,desc,other,(keep 7).trans cur,ptr,fun i hi =>
    (keep i).trans (by fin_cases i <;> first | exact save _ | contradiction)⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
