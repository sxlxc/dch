module

public import DCH.Unified.Merger.MergerBands.State
public import DCH.Unified.Merger.MergerBands.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Init

abbrev State := Store 48 10
abbrev Code := Routine 48 10

def save : Step 48 10 := .seq (.copy 0 16) (.copy 1 32)
def both : Routine 32 10 := Banks.join (Patch.sideRoutine false) (Patch.sideRoutine true) 8
def load : Code := Banks.join createMergerCoreRoutine both 8
def publishHeader : Step 48 10 := .seqList [.alloc 10,.write 10 0 9,.write 10 1 32,.write 10 2 16,.copy 10 9]

theorem report_mono {d : Directory} {h g : Rows 10} {w : Word} {l : LocatorTable}
    {ps : List Point} {ads : List ℕ} (a : ReportPacket10 d h l w ps ads)
    (inc : Seed.Contains h g) : ReportPacket10 d g l w ps ads := by
  induction ps generalizing w ads with
  | nil => cases ads <;> exact a
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨cur,r,lk,b,n,tl⟩ := a
      exact ⟨cur,r,inc _ _ lk,b,n,ih tl⟩

theorem both_runs {d : Directory} {I : Inputs} {aa bb : List ℕ}
    {a b : Fin 16 → Word} {f : Rows 10}
    (dir : DirStored10 d f I.points)
    (left : Packet10 d f (a 0) I.left aa) (right : Packet10 d f (b 0) I.right bb) :
    ∃ t l r xs ys, both.Runs (Banks.store a b f) t (32*(I.left.length+I.right.length)+283)
        (f.keys.card+I.left.length+I.right.length+8) ∧
      t.heap = r ∪ l ∪ f ∧ r.Disjoint l ∧ (r ∪ l).Disjoint f ∧
      Patch.Chain l (t.reg 0) xs ∧ Patch.Chain r (t.reg 16) ys ∧
      xs.map Prod.snd = PerturbBridge.west I ∧ ys.map Prod.snd = PerturbBridge.east I := by
  obtain ⟨u,l,xs,go,hu,dl,x,wx,_⟩ :=
    Patch.sideRoutine_runs (s:=⟨a,f⟩) false dir left
  change u.heap = l ∪ f at hu
  change l.Disjoint f at dl
  have more := extendDir dl dir
  have packet := extendPacket dl right
  rw [← hu] at more packet
  obtain ⟨v,r,ys,run,hv,dr,y,ey,_⟩ :=
    Patch.sideRoutine_runs (s:=⟨b,u.heap⟩) true more packet
  have full := Banks.runs (b:=b) 8 go run
  change r.Disjoint u.heap at dr
  change v.heap = r ∪ u.heap at hv
  rw [hu,rows_disjoint_union_right] at dr
  have sz : u.size ≤ f.keys.card + (I.left.length + 4) := go.output_size
  simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at full
  refine ⟨_,l,r,xs,ys,full.mono (by omega) ?_,hv.trans (by rw [hu,rows_union_assoc]),
    dr.1,rows_disjoint_union_left.mpr ⟨dr.2,dl⟩,?_,?_,wx,ey⟩
  · change max (f.keys.card + _) (u.size + _) ≤ _
    omega
  · rw [show (Banks.store u.reg v.reg v.heap).reg 0 = u.reg 0 from Banks.left_reg _ _ _ 0]
    exact x
  rw [show (Banks.store u.reg v.reg v.heap).reg 16 = v.reg 0 from Banks.right_reg _ _ _ 0]
  exact y

structure Loaded (s : State) (d : Directory) (I : Inputs) (f out : Rows 10)
    (loc : LocatorTable) (ads : List ℕ) : Prop where
  parts : ∃ dir core l r xs ys,
    s.heap = r ∪ l ∪ core ∪ out ∪ f ∧ r.Disjoint l ∧ (r ∪ l).Disjoint core ∧
    (r ∪ l ∪ core).Disjoint (out ∪ f) ∧
    CoreRep d dir I loc core ∧ s.reg 9 = .ptr dir ∧
    Patch.Chain l (s.reg 16) xs ∧ Patch.Chain r (s.reg 32) ys ∧
    xs.map Prod.snd = PerturbBridge.west I ∧ ys.map Prod.snd = PerturbBridge.east I
  packet : ReportPacket10 d s.heap loc (s.reg 0) I.visible ads
  outKeys : out.keys = ads.toFinset
  nd : ads.Nodup
  sep : out.Disjoint f

theorem load_runs {d : Directory} {I : Inputs} {aa bb : List ℕ}
    (s : State) (legal : I.Legal) (dir : DirStored10 d s.heap I.points)
    (left : Packet10 d s.heap (s.reg 16) I.left aa) (right : Packet10 d s.heap (s.reg 32) I.right bb)
    (first : s.reg 16 = s.reg 0) (second : s.reg 32 = s.reg 1) :
    ∃ t out loc ads, load.Runs s t (430*(1+I.left.length+I.right.length))
      (s.size+12*(1+I.left.length+I.right.length)) ∧ Loaded t d I s.heap out loc ads := by
  let a := s.base (R:=16) (K:=32)
  let b : Store 32 10 := ⟨s.extra (R:=16) (K:=32),s.heap⟩
  let x := (b.base (R:=16) (K:=16)).reg
  let y := b.extra (R:=16) (K:=16)
  obtain ⟨u,core,out,i,loc,ads,go,hu,dc,df,dis,k,n,ptr,rep,pkt⟩ :=
    createMergerCoreRoutine_runs d I a s.heap aa bb legal rfl dir (first ▸ left) (second ▸ right)
  have sep := rows_disjoint_union_left.mpr ⟨dc,df⟩
  have dirs := extendDir sep dir
  have px : Packet10 d (core ∪ out ∪ s.heap) (x 0) I.left aa := extendPacket sep left
  have py : Packet10 d (core ∪ out ∪ s.heap) (y 0) I.right bb := extendPacket sep right
  rw [← hu] at dirs px py
  obtain ⟨v,l,r,xs,ys,run,hv,rl,dr,one,two,wx,ey⟩ := both_runs dirs px py
  have eq : Banks.store x y u.heap = (⟨b.reg,u.heap⟩ : Store 32 10) :=
    Store.extend_base (R:=16) (K:=16) (⟨b.reg,u.heap⟩ : Store 32 10)
  rw [eq] at run
  have whole := Banks.runs (b:=b.reg) 8 go run
  rw [show Banks.store a.reg b.reg a.heap = s from Store.extend_base (R:=16) (K:=32) s] at whole
  let t := Banks.store u.reg v.reg v.heap
  have top : t.reg 0 = u.reg 0 := Banks.left_reg _ _ _ 0
  have root : t.reg 9 = u.reg 9 := Banks.left_reg _ _ _ 9
  have lhs : t.reg 16 = v.reg 0 := Banks.right_reg _ _ _ 0
  have rhs : t.reg 32 = v.reg 16 := Banks.right_reg _ _ _ 16
  have inc : Seed.Contains u.heap t.heap := by
    change Seed.Contains u.heap v.heap;rw [hv];exact fun _ _ => under dr
  have sz : u.heap.keys.card ≤ s.heap.keys.card + 4*(1+I.left.length+I.right.length) :=
    go.output_size
  rw [hu,rows_union_assoc,rows_disjoint_union_right] at dr
  refine ⟨t,out,loc,ads,whole.mono (by omega) (by rw [Store.size];omega),
    ⟨⟨i,core,l,r,xs,ys,?_,rl,dr.1,
      rows_disjoint_union_left.mpr ⟨dr.2,rows_disjoint_union_right.mpr ⟨dis,dc⟩⟩,
      rep,root.trans ptr,lhs.symm ▸ one,rhs.symm ▸ two,wx,ey⟩,
      by rw [top];exact report_mono pkt inc,k,n,df⟩⟩
  change v.heap = _
  rw [hv,hu];simp only [rows_union_assoc]

end Init
end DCH.Unified.Merger.MergerBands
