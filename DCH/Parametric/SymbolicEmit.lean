module

public import DCH.Parametric.SymbolicJournal
public import DCH.Parametric.TraceWork

/-! Measured construction of the symbolic report stream from the named
chunk and merger receipts. This includes reading the retired pieces and
copying every handle into the outgoing publication. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

theorem symbolic_arc_time (l r : Option Point) (ps : List Point) :
    (Sentinels.Symbolic.arcStream l r ps).time=12*ps.length+1 := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih => simp only [Sentinels.Symbolic.arcStream,ih,List.length_cons];omega

theorem symbolic_describe_time (l r : Option Point) (cs : List Piece) :
    (Sentinels.Symbolic.describe l r (cs.map Piece.points)).time≤26*lineCount cs+1 := by
  induction cs generalizing l with
  | nil => exact le_rfl
  | cons c cs ih =>
    let last := (c.first::c.rest).getLastD c.first
    let neighbor := (((cs.map Piece.points).head?).bind List.head?).or r
    have part := ih (some last)
    change (Sentinels.Symbolic.arcStream l neighbor (c.first::c.rest)).time+
      (Sentinels.Symbolic.describe (some last) r (cs.map Piece.points)).time+c.rest.length+12≤_
    rw [symbolic_arc_time]
    change _≤26*((c.points++cs.flatMap Piece.points).length)+1
    rw [List.length_append]
    change _≤26*(c.rest.length+1+lineCount cs)+1
    simp only [List.length_cons];omega

def buildSymbolic (l r : Option Point) (cs : List Piece) : TimeM ℕ (List SReport) :=
  let raw := Sentinels.Symbolic.describe l r (cs.map Piece.points)
  ⟨raw.ret,raw.time+cs.length+1⟩

theorem pieces_le_lines (cs : List Piece) : cs.length≤lineCount cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change cs.length+1≤(c.points++cs.flatMap Piece.points).length
    rw [List.length_append];change cs.length+1≤c.rest.length+1+lineCount cs;omega

theorem buildSymbolic_paid (l r : Option Point) (cs : List Piece) :
    (buildSymbolic l r cs).time≤27*lineCount cs+2 := by
  have a := symbolic_describe_time l r cs;have b := pieces_le_lines cs
  change (Sentinels.Symbolic.describe l r (cs.map Piece.points)).time+cs.length+1≤_;omega

def Promotion.emit (tag : Point→ℕ) (z : Promotion) : TimeM ℕ SCall :=
  let gone := retiredHandles tag z
  let born := buildSymbolic none none z.issued.born
  ⟨.publish gone born.ret,born.time+4*(z.old.map lineCount).sum+3*z.old.length+2⟩

def emitPromotions (tag : Point→ℕ) : List Promotion → TimeM ℕ (List SCall)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := x.emit tag
    let t := emitPromotions tag xs
    ⟨a.ret::t.ret,a.time+t.time+1⟩

theorem emitPromotions_ok (tag : Point→ℕ) (v : List Promotion) :
    (emitPromotions tag v).ret=v.map (Promotion.symbolic tag) ∧
    (emitPromotions tag v).time≤27*flow v+3*fanins v+5*v.length+1 := by
  induction v with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons z zs ih =>
    have one := buildSymbolic_paid none none z.issued.born
    refine ⟨congrArg ((z.emit tag).ret :: ·) ih.1,?_⟩
    change (buildSymbolic none none z.issued.born).time+4*(z.old.map lineCount).sum+3*z.old.length+2+(emitPromotions tag zs).time+1≤_
    change _≤27*((z.old.map lineCount).sum+lineCount z.issued.born+flow zs)+3*(z.old.length+fanins zs)+5*(zs.length+1)+1
    omega

def Added.emit {σ rep dep} (tag : Point→ℕ) (z : Added (σ:=σ) rep dep) : TimeM ℕ (List SCall) :=
  let first := buildSymbolic none none z.singleton.born
  let rest := emitPromotions tag z.joins
  ⟨.publish [] first.ret::rest.ret,first.time+rest.time+1⟩

theorem Added.emit_ok {σ rep dep} (tag : Point→ℕ) (z : Added (σ:=σ) rep dep) :
    (z.emit tag).ret=z.symbolic tag ∧
    (z.emit tag).time≤27*z.volume+3*fanins z.joins+5*z.joins.length+4 := by
  have before := buildSymbolic_paid none none z.singleton.born
  obtain ⟨ids,work⟩ := emitPromotions_ok tag z.joins
  refine ⟨congrArg (Sentinels.Symbolic.Call.publish [] (symbolicReports none none z.singleton.born) :: ·) ids,?_⟩
  change (buildSymbolic none none z.singleton.born).time+(emitPromotions tag z.joins).time+1≤27*(lineCount z.singleton.born+flow z.joins)+3*fanins z.joins+5*z.joins.length+4
  omega

def Removed.emit {σ rep dep} (tag : Point→ℕ) (z : Removed (σ:=σ) rep dep) : TimeM ℕ (List SCall) :=
  match z.patch with
  | none => ⟨[.erase (tag z.primary.point)],2⟩
  | some pat =>
    let fresh := buildSymbolic pat.left pat.right pat.born
    let ids := pat.retired.flatMap (fun c => c.points.map tag)
    ⟨[.publish ids fresh.ret,.erase (tag z.primary.point)],fresh.time+4*lineCount pat.retired+4⟩

theorem Removed.emit_ok {σ rep dep} (tag : Point→ℕ) (z : Removed (σ:=σ) rep dep) :
    (z.emit tag).ret=z.symbolic tag ∧ (z.emit tag).time≤27*z.volume+6 := by
  cases e : z.patch with
  | none => simp [emit,symbolic,volume,e]
  | some pat =>
    have pay := buildSymbolic_paid pat.left pat.right pat.born
    simp only [emit,symbolic,volume,e,Option.map_some,Option.getD_some]
    exact ⟨rfl,by omega⟩

end DCH.Parametric.Outer.Catalog
