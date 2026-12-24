module
public import DCH.Unified.Merger.SpineCore.PinPass
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}

def both : Program := .seq 20 (findHead.bank 19) <| .seq 20 (preserve.toRoutine 20) <|
  .seq 20 (pass false) <| .seq 20 (pass true) (finish.toRoutine 20)

def work (x : Data) := (8*x.both.length+10)+1+(5+1+(charge x false+1+(charge x true+1+3)))

structure Done (x : Data) (r : ℕ) (g h k : Heap) : Prop extends State x g k where
  header : k.lookup r = some (headerRow x)
  off : ∀ i, i ∉ x.all.map Loc.cache → k.lookup i = h.lookup i
  endpoints : CutEndpoints x k

theorem empty_assignments (live : LiveGraph x r base g tab) (m : Linked x r g h)
    (τ : Params) (c : Columns) : Assigned x τ c h := by
  intro v mv row lk
  obtain ⟨_,off,far⟩ := away live.graph mv
  have ne : v.cache ∉ (spine x).map SiteData.addr := by
    intro n
    obtain ⟨z,mz,e⟩ := List.mem_map.mp n
    exact far (e ▸ site_mem mz)
  have read := (m.elsewhere v.cache ne off).trans
    (live.placed.cache v (List.mem_toFinset.mpr mv))
  cases Option.some.inj (lk.symm.trans read)
  exact .inl rfl

theorem both_runs (live : LiveGraph x r base g tab) (m : Linked x r g h)
    (sv : Survey x r g τ c) (ne : spine x ≠ []) (sp : Split s.heap h f)
    (cur : s.reg 9 = .ptr r) :
    ∃ u k, both.Runs s u (work x) s.size ∧ Split u.heap k f ∧ Done x r g h k ∧
      Pins x τ c k ∧ Assigned x τ c k ∧ u.reg 0 = s.reg 0 ∧ u.reg 9 = .ptr r ∧ u.reg 21 = ptr (spine x) := by
  obtain ⟨t,run,hp,p,q,w⟩ := head_runs (s:=s.base (R:=16) (K:=19)) live m sp cur ne
  have go := findHead.bank_runs (s.extra (R:=16) (K:=19)) run
  rw [Store.extend_base] at go
  let y : Machine := t.extend (s.extra (R:=16) (K:=19))
  have same (i : Fin 16) : y.reg (Fin.castAdd 19 i) = t.reg i := by
    change (y.base (R:=16) (K:=19)).reg i = _
    rw [show y.base (R:=16) (K:=19) = t from Store.base_extend ..]
  let z := ((y.put 16 (y.reg 0)).put 17 (y.reg 9)).put 21 (y.reg 1)
  have ev : preserve.exec y = some z := by simp +decide [preserve,Step.seqList,Step.exec,z,Store.put]
  have pre : (preserve.toRoutine 20).Runs y z 5 y.size := (Step.sound _ _ ev).1
  have start : Finished z (s.reg 0) (.ptr r) (ptr (spine x)) :=
    ⟨(same 0).trans p,(same 9).trans (q.trans cur),(same 1).trans w⟩
  have part : Split z.heap h f := (show z.heap = s.heap from hp).symm ▸ sp
  obtain ⟨v,j,one,first,st,sep,left,hdr⟩ :=
    pass_runs live sv (initial live m) part m.header start false
  obtain ⟨u,k,two,last,done_,out,right,top⟩ := pass_runs live sv st sep hdr first true
  obtain ⟨pins,off⟩ := combine live.graph left right
  let a := (u.put 0 (u.reg 16)).put 9 (u.reg 17)
  have end_ : finish.exec u = some a := by simp +decide [finish,Step.exec,a,Store.put]
  have close : (finish.toRoutine 20).Runs u a 3 u.size := (Step.sound _ _ end_).1
  have yz : y.size ≤ s.size := go.output_size
  have zz := pre.output_size
  have vz := one.output_size
  have uz := two.output_size
  have size : (s.base (R:=16) (K:=19)).size = s.size := rfl
  refine ⟨_,_,(Routine.seq_runs 20 go (Routine.seq_runs 20 pre (Routine.seq_runs 20 one
    (Routine.seq_runs 20 two close)))).mono le_rfl ?_,out,⟨done_,top,off,?_⟩,pins,
    right.assign (left.assign (empty_assignments live m τ c)),last.tape,last.root,last.head⟩
  · exact max_le size.le (max_le yz (max_le (zz.trans yz)
      (max_le (vz.trans (zz.trans yz)) (uz.trans (vz.trans (zz.trans yz))))))
  intro d c mc
  have n : c.addr ∉ x.all.map Loc.cache := by
    intro hit
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp hit
    exact (away live.graph mv).2.1 (eq.symm ▸ List.mem_map_of_mem (Cut.both mc))
  rw [off _ n]
  exact m.endpoints d c mc

end Pin

end DCH.Unified.Merger.SpineCore.Init
