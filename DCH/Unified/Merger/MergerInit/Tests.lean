module

public import DCH.Unified.Merger.MergerInit.Machine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Machine
open DCH.Perturb.Sparse.Physical (encode)

def oMap : Fin (predRegs polyOrient) ↪ Fin K := Fin.castAddEmb _
def xMap : Fin (predRegs polyCmpX) ↪ Fin K := cmpXMap.trans (Banks.right _ _)

variable {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    {ι : Fin (predRegs P) ↪ Fin K} {s : Mem} {p : TaggedPoint} {r : R}

def taps (ι : Fin (predRegs P) ↪ Fin K) (i : Fin k) (r : R) : List Tap :=
  [(r,0,ι (argXReg i)),(r,1,ι (argYReg i)),(r,2,ι (argTagReg i))]

theorem point.valid (h : point s.heap (s.reg r) p) (i : Fin k) :
    ∀ x ∈ taps ι i r, ∃ w, Fetch s x w := by
  obtain ⟨a,e,v,l,_⟩ := h
  intro x m
  simp only [taps,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨_,a,v,e,l,rfl⟩

theorem point.ready (h : point s.heap (s.reg r) p) (i : Fin k) {xs : List Tap}
    (sub : taps ι i r ⊆ xs) {f : Extra} (ok : ∀ x ∈ xs, ∀ w, Fetch s x w → f x.2.2 = w) :
    f (ι (argXReg i)) = .scalar p.pt.1 ∧ f (ι (argYReg i)) = .scalar p.pt.2 ∧
      f (ι (argTagReg i)) = .scalar (p.tag.code : ℝ) := by
  obtain ⟨a,e,v,l,x,y,z⟩ := h
  exact ⟨ok _ (sub List.mem_cons_self) _ ⟨a,v,e,l,x⟩,
    ok _ (sub (.tail _ List.mem_cons_self)) _ ⟨a,v,e,l,y⟩,
    ok _ (sub (.tail _ (.tail _ List.mem_cons_self))) _ ⟨a,v,e,l,z⟩⟩

def orient (a b c dst : R) : Code :=
  call polyOrient oMap (taps oMap 0 a ++ taps oMap 1 b ++ taps oMap 2 c) dst

def compareX (a b dst : R) : Code :=
  call polyCmpX xMap (taps xMap 0 a ++ taps xMap 1 b) dst

def value (o : Ordering) := Word.scalar (encode o)

theorem orient_runs {a b c : R} {x y z : TaggedPoint} (d : R)
    (ha : point s.heap (s.reg a) x) (hb : point s.heap (s.reg b) y)
    (hc : point s.heap (s.reg c) z) :
    Run (orient a b c d) s (s.put d (value (turn x y z))) (predClock polyOrient+21) s.size := by
  apply Run.mono (call_runs polyOrient oMap _ d ![x,y,z] ?_ ?_ ?_) _ le_rfl
  rotate_left 3
  · change 2*9+1+(predClock polyOrient+1+1) ≤ _;omega
  · intro u m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · exact ha.valid (ι:=oMap) 0 _ m
      exact hb.valid (ι:=oMap) 1 _ m
    exact hc.valid (ι:=oMap) 2 _ m
  · simp [taps,argXReg,argYReg,argTagReg,oMap]
  intro f ok i
  fin_cases i
  · exact ha.ready (ι:=oMap) 0 (fun _ m => List.mem_append_left _ (List.mem_append_left _ m)) ok
  · exact hb.ready (ι:=oMap) 1 (fun _ m => List.mem_append_left _ (List.mem_append_right _ m)) ok
  exact hc.ready (ι:=oMap) 2 (List.subset_append_right ..) ok

theorem compareX_runs {a b : R} {x y : TaggedPoint} (d : R)
    (ha : point s.heap (s.reg a) x) (hb : point s.heap (s.reg b) y) :
    Run (compareX a b d) s (s.put d (value (cmp x y))) (predClock polyCmpX+15) s.size := by
  apply Run.mono (call_runs polyCmpX xMap _ d ![x,y] ?_ ?_ ?_) _ le_rfl
  rotate_left 3
  · change 2*6+1+(predClock polyCmpX+1+1) ≤ _;omega
  · intro u m
    rcases List.mem_append.mp m with m|m
    · exact ha.valid (ι:=xMap) 0 _ m
    exact hb.valid (ι:=xMap) 1 _ m
  · simp [taps,argXReg,argYReg,argTagReg]
  intro f ok i
  fin_cases i
  · exact ha.ready (ι:=xMap) 0 (List.subset_append_left ..) ok
  exact hb.ready (ι:=xMap) 1 (List.subset_append_right ..) ok

theorem value_inj (o z : Ordering) : value o = value z ↔ o = z := by
  cases o <;> cases z <;> norm_num [value,encode]

end Machine
end DCH.Unified.Merger.MergerInit
