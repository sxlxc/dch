module
public import DCH.Unified.Merger.DisjointCoreWindow.PatchEnds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

structure Pair where
  loc : ℕ
  node : ℕ

def pins (v : Loc) : Pair := ⟨v.addr,v.node⟩
def Endpoints.start (e : Endpoints) : Pair := ⟨e.firstLoc,e.firstNode⟩
def Endpoints.stop (e : Endpoints) : Pair := ⟨e.lastLoc,e.lastNode⟩

def Pair.live (p : Pair) (h : Heap) := p.loc ∈ h ∧ p.node ∈ h
def Pair.atPorts (p : Pair) (s : Wide) (l n : Fin 35) :=
  s.reg l = .ptr p.loc ∧ s.reg n = .ptr p.node

def connect (l i r j : Fin 35) : Step 35 10 :=
  .seqList [.write l 1 r,.write r 3 l,.write i 4 j,.write j 3 i]

def joinPair (h : Heap) (a b : Pair) :=
  updField (updField (updField (updField h (some a.loc) 1 (.ptr b.loc))
    (some b.loc) 3 (.ptr a.loc)) (some a.node) 4 (.ptr b.node)) (some b.node) 3 (.ptr a.node)

variable {h f : Heap} {s : Wide} {a b : Pair} {l i r j : Fin 35}

theorem pair_keys (h : Heap) (a b : Pair) : (joinPair h a b).keys = h.keys := by
  simp [joinPair]

theorem Pair.move {k : Heap} (m : a.live h) (eq : k.keys = h.keys) : a.live k := by
  simp only [Pair.live,← Finmap.mem_keys,eq];exact ⟨Finmap.mem_keys.mpr m.1,Finmap.mem_keys.mpr m.2⟩

private theorem poke {s : Wide} {i j : Fin 35} {m n : ℕ} (k : Fin 10)
    (p : s.reg i = .ptr m) (q : s.reg j = .ptr n) (mem : m ∈ s.heap.keys) :
    (Step.write i k j).exec s = some {s with heap := updField s.heap (some m) k (.ptr n)} := by
  obtain ⟨u,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  simp [Step.exec,p,q,updField,lk]

theorem connect_exec (sp : Split s.heap h f) (left : a.live h) (right : b.live h)
    (src : a.atPorts s l i) (dst : b.atPorts s r j) :
    ∃ t, (connect l i r j).exec s = some t ∧ t.reg = s.reg ∧ Split t.heap (joinPair h a b) f := by
  have mem {i} (m : i ∈ h) : i ∈ s.heap.keys := by
    rw [sp.eq,Finmap.mem_keys];exact Finmap.mem_union.mpr (.inl m)
  let u := {s with heap := updField s.heap (some a.loc) 1 (.ptr b.loc)}
  let v := {u with heap := updField u.heap (some b.loc) 3 (.ptr a.loc)}
  let w := {v with heap := updField v.heap (some a.node) 4 (.ptr b.node)}
  let t := {w with heap := updField w.heap (some b.node) 3 (.ptr a.node)}
  refine ⟨t,?_,rfl,?_⟩
  · change (Step.seq (.write l 1 r) (.seq (.write r 3 l) (.seq (.write i 4 j) (.write j 3 i)))).exec s = _
    rw [Step.exec,poke 1 src.1 dst.1 (mem left.1),Option.bind_some]
    rw [Step.exec,poke (s:=u) (i:=r) (j:=l) 3 dst.1 src.1 (by simpa [u] using mem right.1),
      Option.bind_some]
    rw [Step.exec,poke (s:=v) (i:=i) (j:=j) 4 src.2 dst.2 (by simpa [v,u] using mem left.2),
      Option.bind_some]
    exact poke (s:=w) (i:=j) (j:=i) 3 dst.2 src.2 (by simpa [w,v,u] using mem right.2)
  have single {m : ℕ} {g : Heap} (e : m ∈ g) : ∀ i, some m = some i → i ∈ g :=
    fun _ eq => Option.some.inj eq ▸ e
  refine (((sp.poke (single left.1) _ _).poke (single ?_) _ _).poke (single ?_) _ _).poke
    (single ?_) _ _
  all_goals simp only [← Finmap.mem_keys,updField_keys]
  all_goals first
    | exact Finmap.mem_keys.mpr left.2
    | exact Finmap.mem_keys.mpr right.1
    | exact Finmap.mem_keys.mpr right.2

end DCH.Unified.Merger.DisjointCoreWindow
