module

public import DCH.Unified.Merger.SmallSideMerger.Orient
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def initPass (i : Fin 16) : Step 16 10 := .seq (.copy i 10) (.clear 11)

def pass (i : Fin 16) (j f : Fin 10) : CertRefine.Program :=
  .seq 8 ((initPass i).toRoutine 8) (sweep j f)

variable {s : Mem} {d : Directory} {I : Inputs} {xs ys vs : List Cell} {h frame : Rows 10}
    {side : Bool}

theorem pass_runs {i : Fin 16} {j f : Fin 10} (heap : s.heap = h ∪ frame)
    (dis : h.Disjoint frame) (src : Copy.Source h (.report j) xs)
    (nd : (xs.map Cell.addr).Nodup) (ne : j ≠ f) (cur : s.reg i = head xs)
    (nil : s.reg 8 = .nil) :
    ∃ t g, (pass i j f).Runs s t (7*xs.length+5) s.size ∧ t.heap = g ∪ frame ∧
      Edit f h g ∧ Back g f .nil xs ∧ t.reg 11 = lastPtr xs ∧
      (∀ z, z ∉ xs.map Cell.addr → g.lookup z = h.lookup z) ∧
      ∀ l : Fin 16, l.val ≤ 9 → t.reg l = s.reg l := by
  let u := (s.put 10 (head xs)).put 11 .nil
  have init : ((initPass i).toRoutine 8).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp [initPass,Step.exec,u,cur])).1
  obtain ⟨t,g,go,eq,e,b,last,away,save⟩ := sweep_runs (s:=u) heap dis src nd ne
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put,nil])
    (by simp [u,Store.put,ScanSafety.Ref])
  rw [show u.reg 11 = .nil by simp [u,Store.put]] at b last
  refine ⟨t,g,(Routine.seq_runs 8 init go).mono (by omega) (max_le le_rfl init.output_size),
    eq,e,b,last.trans (finish_eq xs),away,?_⟩
  intro l hl
  rw [save l (by omega) (by omega)]
  simp [u,Store.put,show l ≠ 10 by omega,show l ≠ 11 by omega]

theorem spare_wire {a b : Rows 10} (initial : Spare h (xs ++ ys) [] [])
    (e : Edit 3 h b) (f : Edit 4 b a)
    (one : ∀ z, z ∉ xs.map Cell.addr → b.lookup z = h.lookup z)
    (two : ∀ z, z ∉ vs.map Cell.addr → a.lookup z = b.lookup z) :
    Spare a (xs ++ ys) xs vs := by
  have trace (i) (v) (l : a.lookup i = some v) :
      ∃ r, h.lookup i = some r ∧ (∀ j, j ≠ 3 → j ≠ 4 → v j = r j) ∧
        (i ∉ xs.map Cell.addr → v 3 = r 3) ∧ (i ∉ vs.map Cell.addr → v 4 = r 4) := by
    have m : i ∈ a.keys := Finmap.mem_of_lookup_eq_some l
    rw [f.keys,e.keys] at m
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    obtain ⟨u,lu,eu,_⟩ := e.read _ _ rd
    obtain ⟨w,lw,ew,_⟩ := f.read _ _ lu
    obtain rfl := Option.some.inj (lw.symm.trans l)
    refine ⟨r,rd,fun j x y => (ew j y).trans (eu j x),?_,?_⟩
    · intro no
      rw [one _ no] at lu
      rw [ew 3 (by decide),Option.some.inj (lu.symm.trans rd)]
    intro no
    rw [two _ no] at lw
    rw [Option.some.inj (lw.symm.trans lu),eu 4 (by decide)]
  constructor
  · intro i r l no j lo
    obtain ⟨_,lk,eq,_⟩ := trace i r l
    rw [eq j (by omega) (by omega)]
    exact initial.low _ _ lk no _ lo
  · intro i r l no
    obtain ⟨_,lk,_,eq,_⟩ := trace i r l
    exact (eq no).trans (initial.three _ _ lk (by simp))
  · intro i r l no
    obtain ⟨_,lk,_,_,eq⟩ := trace i r l
    exact (eq no).trans (initial.four _ _ lk (by simp))
  intro i r l j hi
  obtain ⟨_,lk,eq,_⟩ := trace i r l
  exact (eq j (by omega) (by omega)).trans (initial.high _ _ lk _ hi)

def wire : CertRefine.Program :=
  .seq 8 (pass 0 1 3) (.seq 8 (rCopy 11 4) (pass 2 5 4))

theorem wire_runs (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (g : RawGraph d I xs ys vs h) (p : Ports s side xs ys vs)
    (initial : Spare h (xs ++ ys) [] []) :
    ∃ t a, wire.Runs s t (7*(xs.length+vs.length)+13) s.size ∧
      t.heap = a ∪ frame ∧ a.Disjoint frame ∧ RawGraph d I xs ys vs a ∧
      Back a 3 .nil xs ∧ Back a 4 .nil vs ∧ Ports t side xs ys vs ∧ t.reg 4 = lastPtr xs ∧ t.reg 11 = lastPtr vs ∧
      Spare a (xs ++ ys) xs vs := by
  have nd := g.unique
  rw [MergeMachine.Unique,List.map_append,List.nodup_append] at nd
  obtain ⟨u,b,one,hu,e,back,last,away,save⟩ := pass_runs (f:=3) heap dis g.first nd.1
    (by decide) p.partner p.nil
  let w := u.put 4 (u.reg 11)
  have mid := rCopy_runs u 11 4
  have port : Ports w side xs ys vs := by
    constructor <;> simp +decide [w,Store.put,save 0 (by decide),save 1 (by decide),
      save 2 (by decide),save 3 (by decide),save 8 (by decide),p.partner,p.short,p.hull,p.flag,p.nil]
  have b' := g.move e (by decide) (by decide)
  obtain ⟨t,a,two,ht,f,prev,endp,outside,keep⟩ := pass_runs (f:=4) (s:=w) hu (e.sep dis) b'.hull
    b'.hull_unique (by decide) port.hull port.nil
  have su := one.output_size
  have sw : w.size = u.size := rfl
  refine ⟨t,a,(Routine.seq_runs 8 one (Routine.seq_runs 8 mid two)).mono (by omega)
    (by omega),ht,f.sep (e.sep dis),
    b'.move f (by decide) (by decide),f.back (by decide) back,prev,
    ⟨(keep 0 (by decide)).trans port.partner,(keep 1 (by decide)).trans port.short,
    (keep 2 (by decide)).trans port.hull,(keep 3 (by decide)).trans port.flag,
    (keep 8 (by decide)).trans port.nil⟩,?_,endp,spare_wire initial e f away outside⟩
  rw [keep 4 (by decide)]
  simp [w,Store.put,last]

end DCH.Unified.Merger.SmallSideMerger
