// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Very basic S-expression parser.  'x is read as (quote x), and
// comments go from a ';' to the end of the line.

package util

import (
	"bufio"
	"fmt"
	"io"
	"strconv"
	"strings"
	"unicode"
)

type SExpKindT int

const (
	SExpInt SExpKindT = iota
	SExpSymbol
	SExpList
)

type SExpT struct {
	Kind    SExpKindT
	Integer int
	Symbol  string
	List    []*SExpT
}

func (sexp *SExpT) String() string {
	switch sexp.Kind {
	case SExpInt:
		return fmt.Sprintf("%d", sexp.Integer)
	case SExpSymbol:
		return sexp.Symbol
	case SExpList:
		if len(sexp.List) == 0 {
			return "()"
		}
		if sexp.IsQuote() {
			return "'" + sexp.List[1].String()
		}
		result := "(" + sexp.List[0].String()
		for _, s := range sexp.List[1:] {
			result += " " + s.String()
		}
		return result + ")"
	}
	panic("bad S-expression")
}

// True if 'sexp' is (quote x), which is how 'x is read.
func (sexp *SExpT) IsQuote() bool {
	return sexp.Kind == SExpList &&
		len(sexp.List) == 2 &&
		sexp.List[0].Kind == SExpSymbol &&
		sexp.List[0].Symbol == "quote"
}

// Parses the first S-expression in 'data'.  Returns nil if there is none.
func ParseSExp(data string) *SExpT {
	return parseSExp(tokenizer(data), nil)
}

// Parses all of the S-expressions in 'data'.
func ParseSExps(data string) []*SExpT {
	tokens := tokenizer(data)
	sexps := []*SExpT{}
	for {
		sexp := parseSExp(tokens, nil)
		if sexp == nil {
			return sexps
		}
		sexps = append(sexps, sexp)
	}
}

// If 'list' is nil, this parses the next S-expression and returns it,
// or nil at the end of the data.  Otherwise it adds S-expressions to
// 'list' until it reads the closing parenthesis, and returns nil.
func parseSExp(tokens func() string, list *SExpT) *SExpT {
	for {
		next := tokens()
		if next == "" {
			if list != nil {
				panic("missing '\x29'")
			}
			return nil
		}
		if next == "\x29" {
			if list == nil {
				panic("unexpected '\x29'")
			} else {
				return nil
			}
		}
		nextSExp := &SExpT{}
		if next == "\x28" {
			nextSExp.Kind = SExpList
			parseSExp(tokens, nextSExp)
		} else if next == "'" {
			quoted := parseSExp(tokens, nil)
			if quoted == nil {
				panic("nothing after a quote")
			}
			nextSExp.Kind = SExpList
			nextSExp.List = []*SExpT{{Kind: SExpSymbol, Symbol: "quote"}, quoted}
		} else {
			i, err := strconv.Atoi(next)
			if err == nil {
				nextSExp.Kind = SExpInt
				nextSExp.Integer = i
			} else {
				nextSExp.Kind = SExpSymbol
				nextSExp.Symbol = next
			}
		}
		if list == nil {
			return nextSExp
		}
		list.List = append(list.List, nextSExp)
	}
}

func tokenizer(data string) func() string {
	reader := bufio.NewReader(strings.NewReader(data))
	return func() string {
		return nextToken(reader)
	}
}

func nextToken(reader *bufio.Reader) string {
	var contents strings.Builder
	readingInteger := false
	readingSymbol := false
	for {
		c, _, err := reader.ReadRune()
		if readingInteger {
			if err != nil || !unicode.IsDigit(c) {
				reader.UnreadRune()
				return contents.String()
			} else {
				contents.WriteRune(c)
				continue
			}
		} else if readingSymbol {
			if err != nil || !isSymbolConstituent(c) {
				reader.UnreadRune()
				return contents.String()
			} else {
				contents.WriteRune(c)
				continue
			}
		} else if err == io.EOF {
			return ""
		} else if err != nil {
			panic(err)
		} else if unicode.IsSpace(c) {
			continue
		} else if c == ';' {
			// A comment, which goes to the end of the line.
			for err == nil && c != '\n' {
				c, _, err = reader.ReadRune()
			}
			continue
		} else if c == '\'' {
			return "'"
		} else if c == '\x28' {
			return "\x28"
		} else if c == '\x29' {
			return "\x29"
		} else if unicode.IsDigit(c) {
			contents.WriteRune(c)
			readingInteger = true
			continue
		} else if isSymbolConstituent(c) {
			contents.WriteRune(c)
			readingSymbol = true
			continue
		}
		panic("Unrecognized s-expression character " + strconv.QuoteRune(c))
	}
}

// The operator characters are there so that Go's operators can be
// symbols.  A '-' followed by digits is a negative integer.
func isSymbolConstituent(r rune) bool {
	return unicode.IsLetter(r) || unicode.IsDigit(r) ||
		strings.ContainsRune(":_*&+-/%|^<>=!", r)
}

/*
func main() {
    data := `(abstract std::vec::Vec (T)
              (struct std::vec::Vec
                (0 (struct RawVec
                      (0 (transparent Unique (transparent NonNull (pointer T))))
                      (1 u64)))
                (1 usize)))`
    sexp := ParseSExp(data)
    fmt.Printf("%s\n", sexp)
}
*/
