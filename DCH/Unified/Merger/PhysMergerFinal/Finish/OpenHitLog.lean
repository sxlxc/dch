module
public import DCH.Unified.Merger.DisjointCore.Rows
import Mathlib.Tactic

/-! Endpoint requests captured before either exterior pair is consumed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore
open TieBookWrapper (bit)

abbrev Journal := Fin 48 → Word
abbrev Triple := Word × Word × Word

def slot (i : Fin 8) (j : Fin 3) : Fin 48 := ⟨3*i.val+j.val,by omega⟩
def entry (book : Journal) (i : Fin 8) : Triple :=
  (book (slot i 0),book (slot i 1),book (slot i 2))

def originSlot (i : Fin 8) (j : Fin 3) : Fin 48 := ⟨24+3*i.val+j.val,by omega⟩
def entryOrigin (book : Journal) (i : Fin 8) : Triple :=
  (book (originSlot i 0),book (originSlot i 1),book (originSlot i 2))

def blank : Triple := (.nil,.nil,.nil)

def hit (index : Loc → ℕ) (z : SiteData) (e : BoundRec) : Triple :=
  if e.kind = .established then match e.line with
    | some l => if l.hitB.isSome then
        (.ptr z.addr,.ptr (l.route.getD (index (l.hitA.getD e.vertex))),bit l.route.isSome)
      else blank
    | none => blank
  else blank

def side (index : Loc → ℕ) (active : Bool) (z : SiteData) (e : BoundRec) : Triple :=
  if active then hit index z e else blank

def triples (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) : Fin 8 → Triple :=
  ![side index left zl zl.lo,side index left zl zl.hi,side index left x x.lo,side index left x x.hi,
    side index right w w.lo,side index right w w.hi,side index right zr zr.lo,side index right zr zr.hi]

def origin (index : Loc → ℕ) (active : Bool) (z : SiteData) (e : BoundRec) : Triple :=
  if active ∧ e.kind = .established then (.ptr z.addr,.ptr (index e.vertex),.nil) else blank

def origins (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) : Fin 8 → Triple :=
  ![origin index left zl zl.lo,origin index left zl zl.hi,origin index left x x.lo,origin index left x x.hi,
    origin index right w w.lo,origin index right w w.hi,origin index right zr zr.lo,origin index right zr zr.hi]

def journal (f g : Fin 8 → Triple) : Journal := fun i =>
  let r := (if i.val < 24 then f else g) ⟨i.val % 24 / 3,by omega⟩
  ![r.1,r.2.1,r.2.2] ⟨i.val % 3,by omega⟩

def log (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) : Journal :=
  journal (triples index zl x w zr left right) (origins index zl x w zr left right)

theorem entry_journal (f g : Fin 8 → Triple) (i : Fin 8) :
    entry (journal f g) i = f i := by fin_cases i <;> rfl

theorem origin_journal (f g : Fin 8 → Triple) (i : Fin 8) :
    entryOrigin (journal f g) i = g i := by fin_cases i <;> rfl

theorem entry_log (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) (i : Fin 8) :
    entry (log index zl x w zr left right) i = triples index zl x w zr left right i :=
  entry_journal _ _ _

abbrev logWidth := 8 * 9

def ledger : Fin 48 ↪ Fin logWidth where
  toFun i := ⟨9*(i.val%24/3)+i.val%3+(if i.val < 24 then 0 else 4),by unfold logWidth;split <;> omega⟩
  inj' := by
    intro i j eq
    have n := congrArg Fin.val eq
    change 9*(i.val%24/3)+i.val%3+(if i.val < 24 then 0 else 4) =
      9*(j.val%24/3)+j.val%3+(if j.val < 24 then 0 else 4) at n
    split_ifs at n <;> omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
