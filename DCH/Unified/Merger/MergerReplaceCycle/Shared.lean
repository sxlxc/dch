module

public import DCH.Merger.TieCut
public import DCH.Unified.Merger.MergerReplaceCycle.LocatePair
public import DCH.Unified.Merger.MergerReplaceCycle.SharedSplice
public import DCH.Unified.Merger.MergerReplaceCycle.Lifecycle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {side : Bool} {L : List Point} {ads : List ℕ}

def branch (side : Bool) (port : Fin 16) (next : Fin 10 → CertRefine.Program) :=
  ifEq port 3 (next (Seed.field side)) (next 1)

private theorem branch_runs {port : Fin 16} {s t : Mem} {i root k peak : ℕ}
    {next : Fin 10 → CertRefine.Program} (ptr : s.reg port = .ptr i)
    (top : s.reg 3 = .ptr root)
    (go : (next (if i = root then Seed.field side else 1)).Runs s t k peak) :
    (branch side port next).Runs s t (k+1) peak := by
  by_cases e : i = root
  · rw [ite_eq_left e] at go
    exact (ifEq_true (by rw [ptr,top,e]) go).mono le_rfl (max_le go.input_size le_rfl)
  rw [ite_eq_right e] at go
  exact (ifEq_false (by simp [ptr,top,e]) go).mono le_rfl (max_le go.input_size le_rfl)

def prefixCode (side : Bool) : CertRefine.Program :=
  .seq 8 (locatePair side) (branch side 10 (fun i =>
    branch (!side) 12 (routine side i)))

/-- Postcondition before repair. The result records the exact replacement
segment and the two freed addresses. All old visible shells still form the
public chain in field five, including the shell at the shared point. -/
def Spliced (d : Directory) (I : Inputs) (loc : LocatorTable) (side : Bool) (p : Point)
    (L : List Point) (h f : Rows 10) (t : Mem) : Prop :=
  let J := I.replace side p L
  ∃ a b c g fresh xs, Pair a b h (d.base p) (loc.locate p) ∧
    Ready a b c h g (loc.locate p) ∧ Result d side L c g f fresh xs t ∧
    a.cache ∉ t.heap ∧ c.victim ∉ t.heap ∧
    (fresh ∪ c.after g xs).keys.card + 2 = h.keys.card + 2*L.length ∧
    J.visible = I.visible ∧ loc.Valid J ∧
    Copy.Source (fresh ∪ c.after g xs) (.report 5) (J.visible.map (Report.shell d loc)) ∧
    ReportPacket10 d t.heap loc (t.reg 0) (I.report J) []

theorem prefixCode_runs {s : Mem} (rep : MergerRep d dir I loc phi h)
    (edit : LegalReplace I side p L) (shared : p ∈ I.side (!side))
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d f (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d f (s.reg 1) L ads) :
    ∃ t, (prefixCode side).Runs s t
        (7*(I.left.length+I.right.length)+46*L.length+90) (s.size+2*L.length) ∧
      t.reg 9 = .ptr dir ∧ Spliced d I loc side p L h f t := by
  obtain ⟨u,a,b,i,go,hu,x,y,z,root,ports,pair,l,r⟩ :=
    locatePair_runs rep edit.exposed edit.present shared heap top cur
  obtain ⟨t,c,g,fresh,xs,run,root',post⟩ :=
    routine_runs rep edit shared pair (hu.trans heap) sep ports stored (x.trans cur) (y.symm ▸ pkt)
  rw [l,r] at run
  have right := branch_runs (side:=!side) (next:=routine side _)
    ports.right root run
  have both := branch_runs (side:=side) (next:=fun i => branch (!side) 12 (routine side i))
    ports.left root right
  have sz := go.output_size
  exact ⟨t,(Routine.seq_runs 8 go both).mono (by omega) (by omega),
    root'.trans (z.trans top),a,b,c,g,fresh,xs,pair,post⟩

end DCH.Unified.Merger.MergerReplaceCycle.Shared

namespace DCH.Unified.Merger.MergerReplaceCycle
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

def sharedRoutine (side : Bool) : Routine regs 10 := (Shared.prefixCode side).bank 64

/-- Shared source edit from just the public registers and caller frame.
The two predecessor searches are charged explicitly. -/
theorem sharedRoutine_runs {d d' : Directory} {dir phi : ℕ} {I : Inputs}
    {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {s : Store regs 10} {h f : Rows 10} {ads : List ℕ}
    (rep : FullRep d dir I loc phi h) (same : ∀ q ∈ I.points, d'.base q = d.base q)
    (edit : LegalReplace I side p L) (gone : p ∉ L) (shared : p ∈ I.side (!side))
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' f (s.reg 1) L ads) :
    ∃ t, (sharedRoutine side).Runs s t (7*(I.left.length+I.right.length)+46*L.length+90)
        (C*(1+I.left.length+I.right.length+L.length)+f.keys.card) ∧
      t.reg 9 = .ptr dir ∧ p ∉ (I.replace side p L).side side ∧
      Shared.Spliced d' I loc side p L h f (t.base (R:=16) (K:=64)) := by
  obtain ⟨v,run,root,post⟩ := Shared.prefixCode_runs (s:=s.base (R:=16) (K:=64))
    (rep.rep_congr_dir same).toMergerRep edit shared heap sep stored top cur pkt
  let ext := s.extra (R:=16) (K:=64)
  have bank := (Shared.prefixCode side).bank_runs ext run
  unfold ext at bank
  rw [Store.extend_base] at bank
  refine ⟨v.extend ext,bank.mono le_rfl ?_,?_,Tie.erased rep.toMergerRep.legal edit gone,by rw [Store.base_extend];exact post⟩
  · change s.size+2*L.length ≤ _
    rw [Store.size,heap,rows_union_card sep,Nat.mul_add C _ L.length]
    have lo : 2 ≤ C := by unfold C MergerReplace.C; omega
    have len := Nat.mul_le_mul_right L.length lo
    have sz := rep.live_space
    omega
  have low (i : Fin 16) : (v.extend ext).reg (Fin.castAdd 64 i) = v.reg i := by simp [Store.extend]
  exact (low 9).trans root

end DCH.Unified.Merger.MergerReplaceCycle
